(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE PASSAGE FROM THE POINTS OF  *)
(* THE LOCAL HECKE ALGEBRA TO ITS MODULE, AND THE HECKE OPERATORS AT THE     *)
(* PRIMES OF THE LEVEL AND AT p AS ELEMENTS OF THE ALGEBRA.                  *)
(*                                                                           *)
(* The setting is that of ML_T1_HECKE_AT_Q (FLT/ml_aut_rungrank_q.ml):       *)
(* a corner realization (eT, bT, n, es, ms, i0, pik, e) of the localized     *)
(* H^1 of Gamma_0(N) over a complete discrete valuation ring O with residue  *)
(* field k (the notions of FLT/ml_aut_t1.ml). Th = hecke_local_algebra       *)
(* O (gamma0_hecke_algebra N sp) k pl theta is the local anemic algebra, Mo  *)
(* its module, and e maps Mo isomorphically onto the corner, the image of    *)
(* the idempotent es i0 in H^1(N; O). The points of Th are the homomorphisms *)
(* chi i : Th -> pa i, i < np, into complete discrete valuation rings with   *)
(* structure maps ha i of GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS; the cast of a   *)
(* class y over O along h is the class x |-> h (y x). A class over the ring  *)
(* of a point has the system of the point if T_l acts on it as chi i (T_l)   *)
(* for the primes l outside sp.                                              *)
(*                                                                           *)
(* THE MAIN STATEMENTS.                                                      *)
(* ML_T1_CORNER_PASSAGE: let q be a prime and tq an element of Th. If at     *)
(*   every point i every class zc over pa i in the span of the casts of the  *)
(*   corner with the system of the point has T_q zc = chi i tq zc, then      *)
(*   e (eT tq x) = T_q (e x) on Mo.                                          *)
(* ML_T1_CORNER_POINT_OCCURS: some point of Th into a complete discrete      *)
(*   valuation ring has a nonzero class of its system in the span of the     *)
(*   casts of the corner.                                                    *)
(* ML_T1_CORNER_UQ_AT_POINT: under three hypotheses on the level (at a prime *)
(*   t with t^2 | N: t^3 does not divide N, t <> p and thetabar (INL t) = 0; *)
(*   the residual diamonds are 1; at a prime t that divides N exactly once   *)
(*   the newforms of the points have level divisible by t and their signs    *)
(*   a_t reduce to thetabar (INL t)), at a point with a field of fractions   *)
(*   (Fr, jf): on the classes over Fr of the system of the point in the span *)
(*   of the casts of the corner, U_t = 0 if t^2 | N, and U_t U_t = 1 if t    *)
(*   divides N exactly once.                                                 *)
(* ML_T1_CORNER_UQ: under the same hypotheses U_q (e x) = 0 on Mo if         *)
(*   q^2 | N, and U_q (U_q (e x)) = e x if q divides N exactly once.         *)
(* ML_T1_HECKE_AT_P: if p does not divide N and rT is a representation of    *)
(*   the absolute Galois group over Th, adic, with the traces T_l and the    *)
(*   determinants l at the Frobenius elements outside sp, with residual      *)
(*   representation rbar, cyclotomic determinant, flat at p, rbar ordinary   *)
(*   at p and absolutely irreducible, then some unit tp of Th has            *)
(*   e (eT tp x) = T_p (e x) on Mo. The proof uses MG_PA_G4 of FLT/          *)
(*   mg_pa_g4.ml (the unit root of the                                       *)
(*   Frobenius polynomial of a good ordinary newform on its unramified       *)
(*   quotient) at the type of the rings of the points.                       *)
(*                                                                           *)
(* HOW THE PROOFS GO. Section 2 (the passage): MLRK_POINTS_PASSAGE reduces   *)
(* the equality of two O-linear maps of a Th-module to identities of sums at *)
(* the points; for y |-> T_q (e y) gm and y |-> e (eT tq y) gm the sums are  *)
(* values of T_q zc and of chi i tq zc for one class zc over the point ring, *)
(* which lies in the span of the casts of the corner and has the system of   *)
(* the point (MLHK_POINT_CLASS_SPAN, MLHK_POINT_CLASS_SYSTEM, MLHK_PASSAGE_  *)
(* SPAN; the Hecke operator of a combination by MLMU_HECKE_T_COMB). Section  *)
(* 3: the corner is a submodule, with the facts of ML_T1_RING as labelled    *)
(* assumptions. Section 4: the passage in the corner; a point occurs because *)
(* otherwise the passage would make 0 and 1 of Th act alike on Mo, which is  *)
(* not 0. Section 5: at a point the newform of its system (MLPT_POINT_       *)
(* NEWFORM) with ML_DSCALAR gives a sign u, u u = 1, by which U_t acts on    *)
(* the part of the system at t || N (MLHK_UQ_SIGN_AT_POINT); at t^2 | N the  *)
(* operator U_t is topologically nilpotent on the corner (MLRR_CORNER_       *)
(* TOPNILPOTENT, the residual eigenvalue being 0) and satisfies the cubic of *)
(* ML_DCUBIC on the part of the system, so it is 0 on the span (MODULE_SPAN_ *)
(* TOPOLOGICALLY_NILPOTENT_CUBIC). Section 6: over the ring of a point the   *)
(* sign is 1 or -1 according to thetabar (INL q), the same at all points as  *)
(* 1 <> -1 in k, so the passage applies with tq = 0, 1 or -1 of Th. Section  *)
(* 7: at a point the newform of the character away from sp DIFF {p} has a_p  *)
(* in the ring of its embedding iota, and T_p acts as iota (a_p) on the part *)
(* of the system (MLHK_GOOD_PRIME_AT_POINT, by ML_DGOOD); with the residual  *)
(* representation at the point and the Frobenius traces (MLHK_POINT_DATA)    *)
(* ML_ATP_UNIT_TP_POINTWISE gives a unit tp of Th with chi i tp = iota i     *)
(* (a_p) at every point, and the passage applies.                            *)
(*                                                                           *)
(* Section 1 holds general lemmas: iterates of a module endomorphism as      *)
(* powers in the ring of endomorphisms (MLHK_RING_POW_ITER),                 *)
(* endomorphisms of a span (MLHK_SPAN_ENDOMORPHISM), integral elements of a  *)
(* field of fractions of a principal ideal domain (MLHK_INTEGRAL_IN_IMAGE),  *)
(* the module of classes inside the module of all functions (MLHK_H1_        *)
(* PRODUCT_FORMS), casts and coefficient maps of classes and of parabolic    *)
(* classes (MLHK_CAST_COEFF_MAP, MLHK_PARABOLIC_SUBMODULE, MLHK_CAST_        *)
(* PARABOLIC, MLHK_SPAN_PARABOLIC, MLHK_PARABOLIC_IN_H1, MLHK_COEFF_MAP_     *)
(* CAST, MLHK_SPAN_COEFF_MAP), a class of sums of scalar multiples of casts  *)
(* (MLHK_POINT_CLASS_SPAN), the cubic lemma in the module of classes (MLHK_  *)
(* H1_SPAN_NILPOTENT_CUBIC), two lemmas on maps of matrices and on residual  *)
(* representations (MLHK_MATRIX_MAP_FACTOR, MLHK_RESIDUAL_HOM). Further      *)
(* general lemmas stand where they are used (MLHK_RING_NEG1_SQ, MLHK_EIGEN_  *)
(* SQUARE, MLHK_SQ_DIVIDES, MLHK_DESCENT_ZERO, MLHK_RESIDUE_ONE_NE_NEG_ONE,  *)
(* MLHK_SPAN_ZERO_SMUL).                                                     *)
(*                                                                           *)
(* The terms of the main statements are built from the theorems whose        *)
(* hypotheses they share (ML_T1_HECKE_AT_Q, GAMMA0_HECKE_LOCAL_ALGEBRA_      *)
(* POINTS, ML_T1_RHO, ML_ATP_UNIT_TP_POINTWISE), so that the blocks of       *)
(* hypotheses are those theorems' texts. No new constant.                    *)
(* It pins the numeral priorities after its needs lines and restores the     *)
(* interface at its end.                                                     *)
(*                                                                           *)
(* THE NEEDS LINES. Every line is used; the comment at each line names what  *)
(* the text cites from it:                                                   *)
(*   ml_aut_rungrank_q.ml  the passage lemma, the coefficient maps of        *)
(*                         parabolic classes, the proof tools; its closure   *)
(*                         holds the files of the corner realization, of the *)
(*                         points of the local algebra, of the multiplicity  *)
(*                         theorems and of the extraction lemmas             *)
(*   ml_aut_t1c.ml         the operators of the corner as scalars of the     *)
(*                         local algebra (for the nilpotence at t^2 | N)     *)
(*   ml_p_castspan.ml      the cubic lemma on spans of casts, sums of        *)
(*                         functions in a submodule                          *)
(*   ml_p_topnil.ml        the topological nilpotence on a corner            *)
(*   ml_p_points.ml        the unit at p from the points; its closure holds  *)
(*                         ml_inputs.ml and mg_pa_g4.ml (MG_PA_G4)           *)
(* In this order a fresh load reads every file of the closure under the      *)
(* numeral priorities of a fresh load of the line that brings it (two files  *)
(* with complex added last).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 37 theorems of this file are kept.  *)
let ml_aut_cornerhecke_saved_tie = !type_invention_error;;

(* MLRK_POINTS_PASSAGE, MLRK_CORNER_FUNCTIONALS, MLRK_COEFF_MAP_PARABOLIC,   *)
(* MLRK_COEFF_EIGEN_ASCENT, MLRK_COEFF_EIGEN_DESCENT, MLRK_FRACTION_FIELD,   *)
(* MLRK_HECKE_POINT_FACTOR, MLRK_RESIDUE_KERNEL_IMAGE, ML_T1_HECKE_AT_Q (its *)
(* hypotheses are the blocks of the statements below), the tools MLRK_USE,   *)
(* MLRK_X_CHOOSE_THEN, MLRK_X_GEN_TAC, MLRK_CTX_TAC; in its closure ML_T1_   *)
(* RING, ML_T1_RHO, MLT1_HECKEDATA, MLT1_PARABOLIC_IN_H1, GAMMA0_HECKE_      *)
(* LOCAL_ALGEBRA_POINTS, DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE, the MLLIFT_   *)
(* lemmas on coefficient maps, ML_DSCALAR, ML_DGOOD, ML_DCUBIC, MLMU_HECKE_  *)
(* T_COMB, MLDP_MODULE_FUNCTIONAL, MLDP_FINITE_ALGEBRA_FREE_BASIS, MLPT_     *)
(* POINT_NEWFORM, MLPT_EIGENCLASS_OF_POINT, MLPT_POINT_OF_EIGENCLASS, and    *)
(* GALOIS_REP_RESIDUE_MAP_QUOTIENT_ORDINARY_AT.                              *)
type_invention_error := false;;
needs "FLT/ml_aut_rungrank_q.ml";;
(* MLT1C_HML_OP_SUBALGEBRA_SCALAR_HOM, MLT1C_HML_CORNER_LOCALIZED; in its    *)
(* closure MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL and COHCARRIER_HECKEDATA_OP_  *)
(* SUBALGEBRA_STRUCTURE.                                                     *)
type_invention_error := false;;
needs "FLT/ml_aut_t1c.ml";;
(* MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_CUBIC, SUBMODULE_FUNCTIONS_RING_SUM.  *)
type_invention_error := false;;
needs "FLT/ml_p_castspan.ml";;
(* MLRR_CORNER_TOPNILPOTENT.                                                 *)
type_invention_error := false;;
needs "FLT/ml_p_topnil.ml";;
(* ML_ATP_UNIT_TP_POINTWISE, MLPT_RESIDUE_MAP_EMBEDDING.                     *)
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;

let ml_aut_cornerhecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A tool: the conjuncts of a theorem as labelled assumptions (it fails if   *)
(* their number is not the number of labels). The proofs below keep the      *)
(* hypotheses of a corner as labelled assumptions and use them by name       *)
(* (MLRK_USE of FLT/ml_aut_rungrank_q.ml).                                   *)
(* ------------------------------------------------------------------------- *)

let MLHK_LABELS (labs:string list) : thm_tactic =
  fun th ->
    let cs = CONJUNCTS th in
    if length cs = length labs
    then MAP_EVERY (fun (l,c) -> LABEL_TAC l c) (zip labs cs)
    else failwith "MLHK_LABELS: the number of conjuncts";;

(* ========================================================================= *)
(* The terms of the main statements. The blocks of hypotheses on the level,  *)
(* the coefficient ring and the corner realization are those of the theorem  *)
(* ML_T1_HECKE_AT_Q (FLT/ml_aut_rungrank_q.ml) and are taken from it:        *)
(*   mlhk_ahead   qbar_setting qb, FINITE sp, p IN sp, FINITE k              *)
(*   mlhk_fin     FINITE sp, FINITE k                                        *)
(*   mlhk_ant0    the seventeen hypotheses on N, sp, O, k, pl, theta,        *)
(*                thetabar, l0, p                                            *)
(*   mlhk_corner  the nineteen clauses of a corner realization (eT, bT, n,   *)
(*                es, ms, i0, pik, e)                                        *)
(* The points of the local algebra are the witnesses np, pa, ha, chi of      *)
(* GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS with its three clauses (mlhk_pts).      *)
(* ========================================================================= *)

let mlhk_a_vs,mlhk_a_ant =
  let vs,bod = strip_forall(concl ML_T1_HECKE_AT_Q) in
  let a,c = dest_imp bod in vs,conjuncts a;;
if not(length mlhk_a_vs = 20 && length mlhk_a_ant = 47)
then failwith "mlhk: the shape of ML_T1_HECKE_AT_Q" else ();;
let mlhk_blk i j = map (fun m -> el m mlhk_a_ant) (i -- j);;
let mlhk_ahead = mlhk_blk 0 3;;
let mlhk_fin = [el 1 mlhk_a_ant; el 3 mlhk_a_ant];;
let mlhk_ant0 = mlhk_blk 4 20;;
let mlhk_corner = mlhk_blk 25 43;;
let mlhk_rho12 = mlhk_blk 44 45;;
let mlhk_var s = find (fun v -> fst(dest_var v) = s) mlhk_a_vs;;
let mlhk_v17 = map mlhk_var
 ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar"; "l0"; "p"; "eT"; "bT";
  "n"; "es"; "ms"; "i0"; "pik"; "e"];;
let mlhk_qb = mlhk_var "qb" and mlhk_q = mlhk_var "q"
and mlhk_rT = mlhk_var "rT";;

let mlhk_np,mlhk_pa,mlhk_ha,mlhk_chi,mlhk_pts =
  let th = ISPECL (map mlhk_var ["O"; "k"; "pl"; "N"; "sp"; "theta"])
             GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS in
  let vs,b = strip_exists(rand(concl th)) in
  if not(length vs = 4) then failwith "mlhk: the points theorem" else
  let nw = map2 (fun s v -> mk_var(s,type_of v))
                ["np"; "pa"; "ha"; "chi"] vs in
  el 0 nw,el 1 nw,el 2 nw,el 3 nw,vsubst (zip nw vs) b;;

(* The types: R of O, K of k, Q of qb; X of the local algebra; PX of the     *)
(* rings of its points; a point (Ap, hAp, chp) with a field of fractions     *)
(* (Fr, jf); a class zc over Ap.                                             *)

let mlhk_r_ty = hd(snd(dest_type(type_of(mlhk_var "O"))));;
let mlhk_k_ty = hd(snd(dest_type(type_of(mlhk_var "k"))));;
let mlhk_q_ty = hd(snd(dest_type(type_of mlhk_qb)));;
let mlhk_x_ty = hd(snd(dest_type(type_of(mlhk_var "eT"))));;
let mlhk_px_ty =
  hd(snd(dest_type(snd(dest_fun_ty(type_of mlhk_pa)))));;
let mlhk_Ap = mk_var("Ap",mk_type("ring",[mlhk_px_ty]));;
let mlhk_hAp = mk_var("hAp",mk_fun_ty mlhk_r_ty mlhk_px_ty);;
let mlhk_chp = mk_var("chp",mk_fun_ty mlhk_x_ty mlhk_px_ty);;
let mlhk_Fr = mk_var("Fr",`:F ring`);;
let mlhk_jf = mk_var("jf",mk_fun_ty mlhk_px_ty `:F`);;
let mlhk_tq = mk_var("tq",mlhk_x_ty);;
let mlhk_zc = mk_var("zc",mk_fun_ty `:int^2^2` mlhk_px_ty);;
let mlhk_rbar =
  mk_var("rbar",
    mk_fun_ty (mk_fun_ty mlhk_q_ty mlhk_q_ty)
              (mk_type("cart",[mk_type("cart",[mlhk_k_ty; `:2`]); `:2`])));;

(* The texts that occur again and again. *)

let mlhk_s_top = "(group_carrier(unit_group(integer_mod_ring N)))";;
let mlhk_s_th =
  "(hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta)"
and mlhk_s_pj =
  "(hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta)"
and mlhk_s_mo =
  "(cohcarrier_ml_at O N " ^ mlhk_s_top ^ " sp k pl thetabar)"
and mlhk_s_tn = "cohcarrier_hecke_t N " ^ mlhk_s_top
and mlhk_s_gam = "(cohcarrier_gamma_h N " ^ mlhk_s_top ^ ")"
and mlhk_s_h1 a =
  "(cohcarrier_h1 N " ^ mlhk_s_top ^ " (ring_module " ^ a ^ "))";;
let mlhk_s_cor =
  "(IMAGE (es i0) (group_carrier (FST " ^ mlhk_s_h1 "O" ^ ")))";;

(* The nine clauses of a point (Ap, hAp, chp) of the local algebra into a    *)
(* complete discrete valuation ring; a field of fractions.                   *)

let mlhk_s_point =
  "DVR Ap /\\ (?mp. maximal_ideal Ap mp /\\ adically_complete Ap mp /\\ " ^
  "FINITE(ring_carrier(quotient_ring Ap mp))) /\\ ring_char Ap = 0 /\\ " ^
  "ring_homomorphism (O,Ap) hAp /\\ finite_algebra (O,Ap) hAp /\\ " ^
  "(!c. c IN ring_carrier O /\\ ring_unit Ap (hAp c) ==> ring_unit O c) /\\ " ^
  "ring_homomorphism (" ^ mlhk_s_th ^ ",Ap) chp /\\ " ^
  "(!c. c IN ring_carrier O ==> chp ((hecke_local_structure O " ^
  "(gamma0_hecke_algebra N sp) k pl theta) c) = hAp c) /\\ " ^
  "(!x. x IN ring_carrier " ^ mlhk_s_th ^ " /\\ ring_unit Ap (chp x) " ^
  "==> ring_unit " ^ mlhk_s_th ^ " x)";;
let mlhk_pvars = mlhk_v17 @ [mlhk_Ap; mlhk_hAp; mlhk_chp];;
let mlhk_point = conjuncts(mlrk_parse_ctx mlhk_pvars mlhk_s_point);;
let mlhk_fof =
  mlrk_parse_ctx (mlhk_pvars @ [mlhk_Fr; mlhk_jf])
   "field_of_fractions (Ap,Fr) jf";;

(* The three hypotheses on the level: (L1) at a prime t with t^2 | N: t^3    *)
(* does not divide N, t <> p and the residual eigenvalue of U_t is 0; (L2)   *)
(* the residual diamonds are 1; (L3) at a prime t that divides N exactly     *)
(* once: for every point and every newform (M0, f0, e0) of its system, t     *)
(* divides M0 and the sign a_t(f0) reduces to thetabar (INL t).              *)

let mlhk_l1 = mlrk_parse_ctx mlhk_v17
 ("!t. prime t /\\ t EXP 2 divides N " ^
  "==> ~(t EXP 3 divides N) /\\ ~(t = p) /\\ thetabar (INL t) = ring_0 k");;
let mlhk_l2 = mlrk_parse_ctx mlhk_v17
 ("!d. d IN " ^ mlhk_s_top ^ " ==> thetabar (INR d) = ring_1 k");;
let mlhk_l3 =
  let tv = `t:num` in
  let bod = mlrk_parse_ctx (mlhk_v17 @ [tv; mlhk_Ap])
   ("!hAp chp M0 f0 e0. " ^
    "prime t /\\ t divides N /\\ ~(t EXP 2 divides N) /\\ " ^
    mlhk_s_point ^ " /\\ " ^
    "M0 divides N /\\ newform M0 2 f0 /\\ " ^
    "qcoefficient (&1) f0 1 = Cx(&1) /\\ " ^
    "gamma0_normalized_eigenform M0 2 f0 /\\ " ^
    "ring_monomorphism (subring_generated complex_ring " ^
    "{qcoefficient (&1) f0 l | l | prime l /\\ ~(l divides M0) /\\ " ^
    "~(l IN sp)}," ^
    "Ap) e0 /\\ " ^
    "(!l. prime l /\\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = chp (" ^
    mlhk_s_pj ^ " (heckerest N (hecke l 2)))) " ^
    "==> t divides M0 /\\ " ^
    "(qcoefficient (&1) f0 t = Cx(&1) ==> thetabar (INL t) = ring_1 k) /\\ " ^
    "(qcoefficient (&1) f0 t = --Cx(&1) " ^
    "==> thetabar (INL t) = ring_neg k (ring_1 k))") in
  list_mk_forall([tv; mlhk_Ap],bod);;
let mlhk_level = [mlhk_l1; mlhk_l2; mlhk_l3];;

(* The classes over Fr of the system of a point in the span of the casts of  *)
(* the corner (the set of the statement on the multiplicity at a point).     *)

let mlhk_fvars = mlhk_pvars @ [mlhk_Fr; mlhk_jf];;
let mlhk_setm = mlrk_parse_ctx mlhk_fvars
 ("{z | z IN module_span Fr " ^ mlhk_s_h1 "Fr" ^
  " (IMAGE (\\y. RESTRICTION " ^ mlhk_s_gam ^ " (\\x. jf (hAp (y x)))) " ^
  mlhk_s_cor ^ ") /\\ " ^
  "(!l. prime l /\\ ~(l IN sp) ==> " ^ mlhk_s_tn ^
  " l (ring_module Fr) z = SND " ^ mlhk_s_h1 "Fr" ^
  " (jf (chp (" ^ mlhk_s_pj ^ " (heckerest N (hecke l 2))))) z)}");;

(* (T3) ML_T1_CORNER_UQ_AT_POINT. *)

let mlhk_t3_concl =
  let sv = mk_var("setm",type_of mlhk_setm) in
  vsubst [mlhk_setm,sv]
   (mlrk_parse_ctx (mlhk_fvars @ [sv])
     ("(!t zc. prime t /\\ t EXP 2 divides N /\\ zc IN setm " ^
      "==> " ^ mlhk_s_tn ^ " t (ring_module Fr) zc = " ^
      "group_id (FST " ^ mlhk_s_h1 "Fr" ^ ")) /\\ " ^
      "(!t zc. prime t /\\ t divides N /\\ ~(t EXP 2 divides N) /\\ " ^
      "zc IN setm " ^
      "==> " ^ mlhk_s_tn ^ " t (ring_module Fr) (" ^ mlhk_s_tn ^
      " t (ring_module Fr) zc) = zc)"));;
let mlhk_t3_hyps =
  mlhk_fin @ mlhk_ant0 @ mlhk_level @ mlhk_corner @ mlhk_point @ [mlhk_fof];;
let mlhk_t3_tm =
  list_mk_forall(mlhk_fvars,
    mk_imp(list_mk_conj mlhk_t3_hyps,mlhk_t3_concl));;

(* (T2) ML_T1_CORNER_PASSAGE and (T1) ML_T1_CORNER_POINT_OCCURS: a class zc  *)
(* over a point ring in the span of the casts of the corner (mlhk_zin), with *)
(* the system of the point (mlhk_zeig).                                      *)

let mlhk_zvars = mlhk_v17 @ [mlhk_q; mlhk_tq; mlhk_Ap; mlhk_hAp; mlhk_chp;
                             mlhk_zc];;
let mlhk_zin = mlrk_parse_ctx mlhk_zvars
 ("zc IN module_span Ap " ^ mlhk_s_h1 "Ap" ^
  " (IMAGE (\\y. RESTRICTION " ^ mlhk_s_gam ^ " (\\x. hAp (y x))) " ^
  mlhk_s_cor ^ ")");;
let mlhk_zeig = mlrk_parse_ctx mlhk_zvars
 ("!l. prime l /\\ ~(l IN sp) ==> " ^ mlhk_s_tn ^
  " l (ring_module Ap) zc = SND " ^ mlhk_s_h1 "Ap" ^
  " (chp (" ^ mlhk_s_pj ^ " (heckerest N (hecke l 2)))) zc");;
let mlhk_zne = mlrk_parse_ctx mlhk_zvars
 ("~(zc = group_id (FST " ^ mlhk_s_h1 "Ap" ^ "))");;
let mlhk_zconc = mlrk_parse_ctx mlhk_zvars
 (mlhk_s_tn ^ " q (ring_module Ap) zc = SND " ^ mlhk_s_h1 "Ap" ^
  " (chp tq) zc");;
let mlhk_pass_pt =
  let i = mk_var("i",type_of mlhk_np) in
  let at t = vsubst [mk_comb(mlhk_pa,i),mlhk_Ap; mk_comb(mlhk_ha,i),mlhk_hAp;
                     mk_comb(mlhk_chi,i),mlhk_chp] t in
  list_mk_forall([i; mlhk_zc],
    mk_imp(list_mk_conj [mk_binary "<" (i,mlhk_np); at mlhk_zin;
                         at mlhk_zeig],
           at mlhk_zconc));;
let mlhk_qvars = mlhk_v17 @ [mlhk_q; mlhk_tq];;
let mlhk_pass_concl = mlrk_parse_ctx mlhk_qvars
 ("!x. x IN group_carrier (FST " ^ mlhk_s_mo ^ ") " ^
  "==> e (eT tq x) = " ^ mlhk_s_tn ^ " q (ring_module O) (e x)");;
let mlhk_tq_in = mlrk_parse_ctx mlhk_qvars
 ("tq IN ring_carrier " ^ mlhk_s_th);;
let mlhk_t2_hyps =
  mlhk_fin @ mlhk_ant0 @ mlhk_corner @
  [el 21 mlhk_a_ant; mlhk_tq_in; mlhk_pts; mlhk_pass_pt];;
let mlhk_t2_tm =
  list_mk_forall(mlhk_v17 @ [mlhk_q; mlhk_tq; mlhk_np; mlhk_pa; mlhk_ha;
                             mlhk_chi],
    mk_imp(list_mk_conj mlhk_t2_hyps,mlhk_pass_concl));;
let mlhk_t1_hyps = mlhk_fin @ mlhk_ant0 @ mlhk_corner;;
let mlhk_t1_tm =
  list_mk_forall(mlhk_v17,
    mk_imp(list_mk_conj mlhk_t1_hyps,
      list_mk_exists([mlhk_Ap; mlhk_hAp; mlhk_chp; mlhk_zc],
        list_mk_conj(mlhk_point @ [mlhk_zin; mlhk_zne; mlhk_zeig]))));;

(* (P) ML_T1_HECKE_AT_P: at a level N prime to p, a unit of the local        *)
(* algebra acts as T_p. The hypotheses on the representation rT over the     *)
(* local algebra and on the residual representation rbar: rT is adic; its    *)
(* traces and determinants at the Frobenius elements outside sp (the two     *)
(* clauses of ML_T1_HECKE_AT_Q); its residue is rbar on the Galois group,    *)
(* its determinant is cyclotomic, it is flat at p (three clauses of the      *)
(* conclusion of ML_T1_RHO at the instance); rbar is ordinary at p and       *)
(* absolutely irreducible.                                                   *)

let mlhk_rho_cl =
  let bod = snd(strip_forall(concl ML_T1_RHO)) in
  let rTv,cb = dest_exists(rand bod) in
  let cb1 = inst [mlhk_r_ty,`:B`] cb in
  let fv s = find (fun x -> fst(dest_var x) = s) (frees cb1) in
  let cb2 = vsubst [mlhk_qb,fv "k"; mlhk_var "O",fv "O";
                    mlhk_var "k",fv "kf"; mlhk_var "pl",fv "pl";
                    mlhk_var "theta",fv "theta"; mlhk_var "N",fv "N";
                    mlhk_var "sp",fv "sp"; mlhk_rbar,fv "rbar";
                    mlhk_var "p",fv "lam"; mlhk_rT,fv "rT"] cb1 in
  conjuncts cb2;;
if not(length mlhk_rho_cl = 8) then failwith "mlhk: ML_T1_RHO" else ();;
let mlhk_rb_vars =
  mlhk_qb :: map mlhk_var ["N"; "sp"; "k"; "theta"; "p"] @ [mlhk_rbar];;
let mlhk_rb_irr = mlrk_parse_ctx mlhk_rb_vars
 "galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k rbar";;
let mlhk_rb_ord = mlrk_parse_ctx mlhk_rb_vars
 "galois_rep_ordinary_at (subfield_generated qb {},qb) I k rbar p";;
let mlhk_rhop =
  mlhk_rho12 @
  [el 1 mlhk_rho_cl; el 4 mlhk_rho_cl; rand(el 7 mlhk_rho_cl);
   mlhk_rb_ord; mlhk_rb_irr];;
let mlhk_p_ndiv = mlrk_parse_ctx mlhk_v17 "~(p divides N)";;
let mlhk_p_concl = mlrk_parse_ctx mlhk_v17
 ("?tp. tp IN ring_carrier " ^ mlhk_s_th ^ " /\\ " ^
  "ring_unit " ^ mlhk_s_th ^ " tp /\\ " ^
  "(!x. x IN group_carrier (FST " ^ mlhk_s_mo ^ ") " ^
  "==> e (eT tp x) = " ^ mlhk_s_tn ^ " p (ring_module O) (e x))");;
let mlhk_p_hyps =
  mlhk_ahead @ mlhk_ant0 @ [mlhk_p_ndiv] @ mlhk_corner @ mlhk_rhop;;
let mlhk_p_vars = [mlhk_qb] @ mlhk_v17 @ [mlhk_rT; mlhk_rbar];;
let mlhk_p_tm =
  list_mk_forall(mlhk_p_vars,
    mk_imp(list_mk_conj mlhk_p_hyps,mlhk_p_concl));;

(* The labels of the blocks, for MLHK_LABELS. *)

let mlhk_lab_fin = ["finsp"; "fink"];;
let mlhk_lab_ahead = ["qbar"; "finsp"; "psp"; "fink"];;
let mlhk_lab_ant0 =
  ["n0"; "primes"; "dvro"; "ch0"; "res"; "adic"; "theta"; "tbk";
   "tht"; "pl0"; "l0sp"; "l0c"; "l0ne"; "ial"; "pp"; "p2"; "pnu"];;
let mlhk_lab_level = ["lv1"; "lv2"; "lv3"];;
let mlhk_lab_corner =
  ["modT"; "mob"; "eTc"; "eTl"; "split"; "i0n"; "pikh"; "pikc"; "pikg";
   "cpar"; "eiso"; "egen"; "etl"; "bt1"; "bt2"; "bt3"; "bt4"; "bt5"; "bt6"];;
let mlhk_lab_point =
  ["dvrA"; "maxA"; "chA"; "hA"; "finA"; "unitA"; "chp"; "chpO"; "chpunit"];;
let mlhk_lab_rhop =
  ["rad"; "rtr"; "rres"; "rdet"; "rflat"; "rbord"; "rbirr"];;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A ring b of maps of a group G into itself that acts on G by evaluation    *)
(* (module b (G,I)): the powers of the restriction of a map ug to G are the  *)
(* iterates of ug.                                                           *)
(* ------------------------------------------------------------------------- *)

let MLHK_RING_POW_ITER = prove
 (`!(b:(M->M)ring) (G:M group) ug n x.
        module b (G,I) /\
        RESTRICTION (group_carrier G) ug IN ring_carrier b /\
        (!y. y IN group_carrier G ==> ug y IN group_carrier G) /\
        x IN group_carrier G
        ==> ITER n ug x IN group_carrier G /\
            ring_pow b (RESTRICTION (group_carrier G) ug) n x = ITER n ug x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow; ITER] THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x:M` o MATCH_MP MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[I_THM];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`RESTRICTION (group_carrier G) (ug:M->M)`;
      `ring_pow b (RESTRICTION (group_carrier G) (ug:M->M)) n`; `x:M`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[RING_POW; I_THM; RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism f of a module that maps a set s of generators into the    *)
(* span of s maps the span into itself, and restricts to an endomorphism of  *)
(* the span.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MLHK_SPAN_ENDOMORPHISM = prove
 (`!(r:A ring) G (e:A->B->B) s f.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) f /\
        (!x. x IN group_carrier G /\ x IN s
             ==> f x IN module_span r (G,e) s)
        ==> (!x. x IN module_span r (G,e) s
                 ==> f x IN module_span r (G,e) s) /\
            module_homomorphism r
             ((subgroup_generated G (module_span r (G,e) s),e),
              (subgroup_generated G (module_span r (G,e) s),e)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B) (module_span r (G,e) s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
      `{x | x IN group_carrier G /\
            (f:B->B) x IN module_span r (G:B group,e:A->B->B) s}`]
     MODULE_SPAN_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
        MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated G (module_span r (G:B group,e:A->B->B) s)) =
    module_span r (G,e) s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated G (module_span r (G:B group,e:A->B->B) s),e)`;
    `(G:B group,e:A->B->B)`; `module_span r (G:B group,e:A->B->B) s`;
    `f:B->B`] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
      `module_span r (G:B group,e:A->B->B) s`; `f:B->B`]
     MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND];
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* An element of a field of fractions Fr of a principal ideal domain Ar that *)
(* is integral over the integers lies in the image of Ar.                    *)
(* ------------------------------------------------------------------------- *)

let MLHK_INTEGRAL_IN_IMAGE = prove
 (`!(Ar:P ring) (Fr:W ring) (jf:P->W) a.
        PID Ar /\ field_of_fractions (Ar,Fr) jf /\
        integral_element (integer_ring,Fr) (ring_of_int Fr) a
        ==> a IN IMAGE jf (ring_carrier Ar)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(a:W) IN ring_carrier Fr` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FRACTION_IN_IMAGE THEN
  EXISTS_TAC `Fr:W ring` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `Fr:W ring`; `Ar:P ring`; `Fr:W ring`;
    `ring_of_int (Fr:W ring)`; `jf:P->W`; `ring_of_int (Ar:P ring)`;
    `\x:W. x`; `a:W`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  RING_HOMOMORPHISM_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Ar:P ring`; `Fr:W ring`; `jf:P->W`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* H^1(Gamma_H(M), r) inside the module of all functions on Gamma_H(M) with  *)
(* values in r (the product module): its carrier is a submodule, it is the   *)
(* module on that carrier, and scalars, identity, sums, submodules, spans    *)
(* and generated subgroups of the two modules agree.                         *)
(* ------------------------------------------------------------------------- *)

let MLHK_H1_PRODUCT_FORMS = prove
 (`!M (H:int->bool) (r:B ring).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> submodule r
             (product_module (cohcarrier_gamma_h M H)
                             (\i:int^2^2. ring_module r))
             (group_carrier(FST(cohcarrier_h1 M H (ring_module r)))) /\
            (subgroup_generated
              (FST(product_module (cohcarrier_gamma_h M H)
                                  (\i:int^2^2. ring_module r)))
              (group_carrier(FST(cohcarrier_h1 M H (ring_module r)))),
             SND(product_module (cohcarrier_gamma_h M H)
                                (\i:int^2^2. ring_module r))) =
            cohcarrier_h1 M H (ring_module r) /\
            SND(cohcarrier_h1 M H (ring_module r)) =
            SND(product_module (cohcarrier_gamma_h M H)
                               (\i:int^2^2. ring_module r)) /\
            group_id(FST(cohcarrier_h1 M H (ring_module r))) =
            group_id(FST(product_module (cohcarrier_gamma_h M H)
                                        (\i:int^2^2. ring_module r))) /\
            group_mul(FST(cohcarrier_h1 M H (ring_module r))) =
            group_mul(FST(product_module (cohcarrier_gamma_h M H)
                                         (\i:int^2^2. ring_module r))) /\
            (!t. submodule r (cohcarrier_h1 M H (ring_module r)) t
                 ==> submodule r
                      (product_module (cohcarrier_gamma_h M H)
                                      (\i:int^2^2. ring_module r)) t) /\
            (!s. s SUBSET
                 group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
                 ==> module_span r (cohcarrier_h1 M H (ring_module r)) s =
                     module_span r
                      (product_module (cohcarrier_gamma_h M H)
                                      (\i:int^2^2. ring_module r)) s) /\
            (!w. w SUBSET
                 group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
                 ==> subgroup_generated
                      (FST(cohcarrier_h1 M H (ring_module r))) w =
                     subgroup_generated
                      (FST(product_module (cohcarrier_gamma_h M H)
                                          (\i:int^2^2. ring_module r))) w)`,
  let lemma6 = prove
   (`!(r:A ring) (PM:C group#(A->C->C)) s u.
        submodule r PM s
        ==> (submodule r (subgroup_generated (FST PM) s,SND PM) u <=>
             submodule r PM u /\ u SUBSET s)`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND;
                SUBMODULE_OF_SUBGROUP_GENERATED])
  and lemma7 = prove
   (`!(r:A ring) (PM:C group#(A->C->C)) s t.
        module r PM /\ submodule r PM s /\ t SUBSET s
        ==> module_span r (subgroup_generated (FST PM) s,SND PM) t =
            module_span r PM t`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND;
                MODULE_SPAN_SUBGROUP_GENERATED]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `M:num`; `H:int->bool`;
                 `ring_module (r:B ring)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module r (product_module (cohcarrier_gamma_h M H)
                             (\i:int^2^2. ring_module (r:B ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_h1; FST; SND; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP lemma6 th]) THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC lemma7 THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Casts. For a map h of the coefficients the cast of a class y is the       *)
(* function RESTRICTION Gamma (\x. h (y x)): the coefficient map             *)
(* cohcarrier_coeff_map. The parabolic classes are a submodule of H^1; the   *)
(* cast of a parabolic class along a ring homomorphism is parabolic; so is   *)
(* every class in the span of the casts of a set of parabolic classes.       *)
(* ------------------------------------------------------------------------- *)

let MLHK_CAST_COEFF_MAP = prove
 (`!M (H:int->bool) (h:B->C) (y:int^2^2->B).
        RESTRICTION (cohcarrier_gamma_h M H) (\x. h (y x)) =
        cohcarrier_coeff_map M H h y`,
  REWRITE_TAC[cohcarrier_coeff_map; o_DEF]);;

let MLHK_PARABOLIC_SUBMODULE = prove
 (`!M (H:int->bool) (r:B ring).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> submodule r (cohcarrier_h1 M H (ring_module r))
             (period_parabolic_homs (cohcarrier_gamma_h M H)
                                    (ring_module r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:B ring`; `M:num`; `H:int->bool`; `ring_additive_group (r:B ring)`;
    `ring_mul (r:B ring)`] SUBMODULE_PERIOD_PARABOLIC_HOMS) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE]);;

let MLHK_CAST_PARABOLIC = prove
 (`!M (H:int->bool) (O:R ring) (Ar:P ring) (h:R->P) y.
        H subgroup_of unit_group(integer_mod_ring M) /\
        ring_homomorphism (O,Ar) h /\
        y IN period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module O)
        ==> RESTRICTION (cohcarrier_gamma_h M H) (\x. h (y x)) IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module Ar)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MLHK_CAST_COEFF_MAP] THEN
  MATCH_MP_TAC MLRK_COEFF_MAP_PARABOLIC THEN
  EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[]);;

let MLHK_SPAN_PARABOLIC = prove
 (`!M (H:int->bool) (O:R ring) (Ar:P ring) (h:R->P) sm zc.
        H subgroup_of unit_group(integer_mod_ring M) /\
        ring_homomorphism (O,Ar) h /\
        sm SUBSET
        period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module O) /\
        zc IN module_span Ar (cohcarrier_h1 M H (ring_module Ar))
               (IMAGE (\y. RESTRICTION (cohcarrier_gamma_h M H)
                                       (\x. h (y x))) sm)
        ==> zc IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module Ar)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub") (CONJUNCTS_THEN2
   (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "smp") MP_TAC))) THEN
  MATCH_MP_TAC(SET_RULE
   `(s:(int^2^2->P)->bool) SUBSET t ==> zc IN s ==> zc IN t`) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLHK_PARABOLIC_SUBMODULE THEN
    USE_THEN "hsub" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `(t:(int^2^2->P)->bool) SUBSET u ==> s INTER t SUBSET u`) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
  MATCH_MP_TAC MLHK_CAST_PARABOLIC THEN EXISTS_TAC `O:R ring` THEN
  MLRK_USE ["hsub"; "hom"] (fun ths -> REWRITE_TAC ths) THEN
  USE_THEN "smp" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let MLHK_PARABOLIC_IN_H1 = prove
 (`!M (H:int->bool) (r:B ring) z.
        H subgroup_of unit_group(integer_mod_ring M) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module r)
        ==> z IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:B ring` o
    MATCH_MP MLHK_PARABOLIC_SUBMODULE) THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A linear combination, with coefficients c i in a ring Ar, of the casts of *)
(* classes fs i of a set sm of parabolic classes over O: a class in the span *)
(* of the casts of sm, with the expected values. (MLRK_POINT_CLASS of FLT/   *)
(* FLT/ml_aut_rungrank_q.ml gives a parabolic class with these values; the   *)
(* membership in the span is what is new.)                                   *)
(* ------------------------------------------------------------------------- *)

let MLHK_POINT_CLASS_SPAN = prove
 (`!M (H:int->bool) (O:R ring) (Ar:P ring) (h:R->P) sm m (c:num->P)
    (fs:num->int^2^2->R).
        H subgroup_of unit_group(integer_mod_ring M) /\
        ring_homomorphism (O,Ar) h /\
        sm SUBSET
        period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module O) /\
        (!i. i < m ==> c i IN ring_carrier Ar /\ fs i IN sm)
        ==> ?zc. zc IN module_span Ar (cohcarrier_h1 M H (ring_module Ar))
                        (IMAGE (\y. RESTRICTION (cohcarrier_gamma_h M H)
                                                (\x. h (y x))) sm) /\
                 !gm. gm IN cohcarrier_gamma_h M H
                      ==> zc gm =
                          ring_sum Ar {i | i < m}
                           (\i. ring_mul Ar (c i) (h (fs i gm)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "hsub hom smp fam" THEN
  SUBGOAL_THEN
   `submodule Ar
     (product_module (cohcarrier_gamma_h M H)
                     (\i:int^2^2. ring_module (Ar:P ring)))
     (module_span Ar (cohcarrier_h1 M H (ring_module Ar))
       (IMAGE (\y:int^2^2->R. RESTRICTION (cohcarrier_gamma_h M H)
                                (\x. (h:R->P) (y x))) sm))`
  (LABEL_TAC "sub") THENL
   [USE_THEN "hsub" (fun th -> MATCH_MP_TAC(el 5 (CONJUNCTS(MATCH_MP
     (ISPECL [`M:num`; `H:int->bool`; `Ar:P ring`] MLHK_H1_PRODUCT_FORMS)
     th)))) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    USE_THEN "hsub" (fun th -> REWRITE_TAC[th; MODULE_RING_MODULE]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < m
        ==> RESTRICTION (cohcarrier_gamma_h M H)
              (\x. (h:R->P) ((fs:num->int^2^2->R) k x)) IN
            module_span Ar (cohcarrier_h1 M H (ring_module Ar))
             (IMAGE (\y:int^2^2->R. RESTRICTION (cohcarrier_gamma_h M H)
                                      (\x. h (y x))) sm)`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
      MATCH_MP_TAC MLHK_PARABOLIC_IN_H1 THEN
      USE_THEN "hsub" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC MLHK_CAST_PARABOLIC THEN EXISTS_TAC `O:R ring` THEN
      MLRK_USE ["hsub"; "hom"] (fun ths -> REWRITE_TAC ths) THEN
      USE_THEN "smp" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(fs:num->int^2^2->R) k` THEN REWRITE_TAC[] THEN
      USE_THEN "fam" (fun th -> FIRST_ASSUM(fun a ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP th a))))];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (cohcarrier_gamma_h M H)
     (\x. ring_sum (Ar:P ring) {k | k < m}
           (\k. ring_mul Ar ((c:num->P) k)
                 (RESTRICTION (cohcarrier_gamma_h M H)
                   (\x'. (h:R->P) ((fs:num->int^2^2->R) k x')) x)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`Ar:P ring`; `cohcarrier_gamma_h M H`;
      `module_span Ar (cohcarrier_h1 M H (ring_module (Ar:P ring)))
        (IMAGE (\y:int^2^2->R. RESTRICTION (cohcarrier_gamma_h M H)
                                 (\x. (h:R->P) (y x))) sm)`;
      `c:num->P`;
      `\k:num. RESTRICTION (cohcarrier_gamma_h M H)
                (\x. (h:R->P) ((fs:num->int^2^2->R) k x))`;
      `m:num`] SUBMODULE_FUNCTIONS_RING_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "sub" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[MATCH_MP th a])) THEN
    USE_THEN "gen" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `gm:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient map along jf of a cast along h is the cast along jf o h;  *)
(* it maps the span of the casts of sm over Ar into the span of the casts of *)
(* sm over Fr.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLHK_COEFF_MAP_CAST = prove
 (`!M (H:int->bool) (h:B->C) (jf:C->D) (y:int^2^2->B).
        cohcarrier_coeff_map M H jf
         (RESTRICTION (cohcarrier_gamma_h M H) (\x. h (y x))) =
        RESTRICTION (cohcarrier_gamma_h M H) (\x. jf (h (y x)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_coeff_map; RESTRICTION_EXTENSION; o_THM] THEN
  SIMP_TAC[RESTRICTION]);;

let MLHK_SPAN_COEFF_MAP = prove
 (`!M (H:int->bool) (O:R ring) (Ar:P ring) (Fr:W ring) (h:R->P) (jf:P->W)
    sm zc.
        H subgroup_of unit_group(integer_mod_ring M) /\
        ring_homomorphism (O,Ar) h /\ ring_homomorphism (Ar,Fr) jf /\
        sm SUBSET
        period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module O) /\
        zc IN module_span Ar (cohcarrier_h1 M H (ring_module Ar))
               (IMAGE (\y. RESTRICTION (cohcarrier_gamma_h M H)
                                       (\x. h (y x))) sm)
        ==> cohcarrier_coeff_map M H jf zc IN
            module_span Fr (cohcarrier_h1 M H (ring_module Fr))
             (IMAGE (\y. RESTRICTION (cohcarrier_gamma_h M H)
                                     (\x. jf (h (y x)))) sm)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub") (CONJUNCTS_THEN2
   (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "homj") (CONJUNCTS_THEN2
     (LABEL_TAC "smp") MP_TAC)))) THEN
  USE_THEN "hsub" (fun th ->
    LABEL_TAC "modA" (MATCH_MP MODULE_COHCARRIER_H1
      (CONJ th (ISPEC `Ar:P ring` MODULE_RING_MODULE))) THEN
    LABEL_TAC "modF" (MATCH_MP MODULE_COHCARRIER_H1
      (CONJ th (ISPEC `Fr:W ring` MODULE_RING_MODULE)))) THEN
  USE_THEN "homj" (LABEL_TAC "ghom" o
    MATCH_MP GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP) THEN
  MLRK_USE ["hsub"; "ghom"] (fun ths -> LABEL_TAC "cmh"
   (MATCH_MP (REWRITE_RULE[MODULE_RING_MODULE; RING_MODULE_FST_SND]
     (ISPECL [`Ar:P ring`; `Fr:W ring`; `M:num`; `H:int->bool`;
              `ring_module (Ar:P ring)`; `ring_module (Fr:W ring)`;
              `jf:P->W`] MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM))
     (CONJ (el 0 ths) (el 1 ths)))) THEN
  ABBREV_TAC
   `wspan = module_span Fr (cohcarrier_h1 M H (ring_module (Fr:W ring)))
             (IMAGE (\y:int^2^2->R. RESTRICTION (cohcarrier_gamma_h M H)
                              (\x. (jf:P->W) ((h:R->P) (y x)))) sm)` THEN
  SUBGOAL_THEN
   `submodule Fr (cohcarrier_h1 M H (ring_module (Fr:W ring)))
                 (wspan:(int^2^2->W)->bool)`
  (LABEL_TAC "subw") THENL
   [EXPAND_TAC "wspan" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    USE_THEN "modF" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:(int^2^2->P)->bool) SUBSET
    {z | z IN group_carrier(FST(cohcarrier_h1 M H (ring_module Ar))) /\
         cohcarrier_coeff_map M H (jf:P->W) z IN wspan}
    ==> zc IN s ==> cohcarrier_coeff_map M H jf zc IN wspan`) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBMODULE_GEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `FST(cohcarrier_h1 M H (ring_module (Fr:W ring)))` THEN
      USE_THEN "cmh" (fun th -> REWRITE_TAC[th; ETA_AX]) THEN
      USE_THEN "subw" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [SUBMODULE_GEN]);
      MAP_EVERY X_GEN_TAC [`a:P`; `x:int^2^2->P`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "modA" (fun th ->
          MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN th)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`Ar:P ring`; `M:num`; `H:int->bool`; `ring_module (Ar:P ring)`;
        `ring_module (Fr:W ring)`; `jf:P->W`; `a:P`; `(jf:P->W) a`;
        `x:int^2^2->P`] MLLIFT_COEFF_MAP_SMUL) THEN
      REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
      ANTS_TAC THENL
       [USE_THEN "hsub" (fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:P` THEN DISCH_TAC THEN
        USE_THEN "homj" (fun th ->
          MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN
        USE_THEN "subw" (MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "homj" (fun th -> MATCH_MP_TAC(MATCH_MP
          (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `u:int^2^2->P` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->R`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[MLHK_COEFF_MAP_CAST] THEN EXPAND_TAC "wspan" THEN
  MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `w:int^2^2->R` THEN DISCH_TAC THEN
    SUBST1_TAC(SYM(ISPECL
     [`M:num`; `H:int->bool`; `h:R->P`; `jf:P->W`; `w:int^2^2->R`]
     MLHK_COEFF_MAP_CAST)) THEN
    USE_THEN "cmh" (MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    MATCH_MP_TAC MLHK_PARABOLIC_IN_H1 THEN
    USE_THEN "hsub" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MLHK_CAST_PARABOLIC THEN EXISTS_TAC `O:R ring` THEN
    MLRK_USE ["hsub"; "hom"] (fun ths -> REWRITE_TAC ths) THEN
    USE_THEN "smp" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:int^2^2->R` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_CUBIC (FLT/ml_p_castspan.ml) for      *)
(* the modules of classes: O local and Noetherian, Ap free of finite rank    *)
(* over O with field of fractions Fr, sm a submodule of H^1 over O, uo an    *)
(* endomorphism of H^1 over O that maps sm to itself and is topologically    *)
(* nilpotent on sm, uf an endomorphism of H^1 over Fr that covers uo on the  *)
(* casts of sm. A class z in the Fr-span of the casts of sm with             *)
(* uf (uf (uf z)) + jf b (uf z) = jf a (uf (uf z)), a in Ap, b a unit of Ap, *)
(* has uf z = 0.                                                             *)
(* ------------------------------------------------------------------------- *)

let MLHK_H1_SPAN_NILPOTENT_CUBIC = prove
 (`!(O:R ring) mo (Ap:P ring) (h:R->P) n (w:num->P) (Fr:W ring) (jf:P->W)
    M (H:int->bool) sm uo uf a b z.
        H subgroup_of unit_group(integer_mod_ring M) /\
        local_ring O /\ noetherian_ring O /\ maximal_ideal O mo /\
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        field_of_fractions (Ap,Fr) jf /\
        finitely_generated_module O (cohcarrier_h1 M H (ring_module O)) /\
        submodule O (cohcarrier_h1 M H (ring_module O)) sm /\
        module_homomorphism O
         (cohcarrier_h1 M H (ring_module O),
          cohcarrier_h1 M H (ring_module O)) uo /\
        (!y. y IN sm ==> uo y IN sm) /\
        (!y j. y IN sm
               ==> ?d. ITER d uo y IN
                       module_ideal_pow O
                        (cohcarrier_h1 M H (ring_module O)) mo j) /\
        module_homomorphism Fr
         (cohcarrier_h1 M H (ring_module Fr),
          cohcarrier_h1 M H (ring_module Fr)) uf /\
        (!y. y IN sm
             ==> uf (RESTRICTION (cohcarrier_gamma_h M H)
                                 (\x. jf (h (y x)))) =
                 RESTRICTION (cohcarrier_gamma_h M H)
                             (\x. jf (h (uo y x)))) /\
        a IN ring_carrier Ap /\ ring_unit Ap b /\
        z IN module_span Fr (cohcarrier_h1 M H (ring_module Fr))
              (IMAGE (\y. RESTRICTION (cohcarrier_gamma_h M H)
                                      (\x. jf (h (y x)))) sm) /\
        group_mul (FST(cohcarrier_h1 M H (ring_module Fr)))
          (uf (uf (uf z)))
          (SND(cohcarrier_h1 M H (ring_module Fr)) (jf b) (uf z)) =
        SND(cohcarrier_h1 M H (ring_module Fr)) (jf a) (uf (uf z))
        ==> uf z = group_id (FST(cohcarrier_h1 M H (ring_module Fr)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "hsub loc noe max hom fb frac fg ssm homo stab nil homf comp \
             ain bun zin rel" THEN
  USE_THEN "hsub" (fun th ->
    let fo = CONJUNCTS(MATCH_MP (ISPECL
      [`M:num`; `H:int->bool`; `O:R ring`] MLHK_H1_PRODUCT_FORMS) th) in
    LABEL_TAC "amsub" (el 0 fo) THEN
    USE_THEN "ssm" (LABEL_TAC "smpm" o MATCH_MP (el 5 fo)) THEN
    LABEL_TAC "modF" (MATCH_MP MODULE_COHCARRIER_H1
      (CONJ th (ISPEC `Fr:W ring` MODULE_RING_MODULE)))) THEN
  USE_THEN "ssm" (LABEL_TAC "sma" o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
    CONJUNCT1 o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  USE_THEN "frac" (LABEL_TAC "homj" o el 3 o CONJUNCTS o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  (* The casts of the classes over O are classes over Fr. *)
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(cohcarrier_h1 M H (ring_module (O:R ring))))
        ==> RESTRICTION (cohcarrier_gamma_h M H)
              (\x. (jf:P->W) ((h:R->P) (y x))) IN
            group_carrier(FST(cohcarrier_h1 M H (ring_module (Fr:W ring))))`
  (LABEL_TAC "castel") THENL
   [X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `Fr:W ring`; `M:num`; `H:int->bool`;
      `ring_module (O:R ring)`; `ring_module (Fr:W ring)`;
      `\v:R. (jf:P->W) ((h:R->P) v)`; `y:int^2^2->R`]
     MLLIFT_COEFF_MAP_IN_H1) THEN
    REWRITE_TAC[cohcarrier_coeff_map; o_DEF; MODULE_RING_MODULE;
                RING_MODULE_FST_SND] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MLRK_USE ["hom"; "homj"] (fun ths -> MP_TAC(MATCH_MP
      GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP
      (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))))
    THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\y:int^2^2->R. RESTRICTION (cohcarrier_gamma_h M H)
                           (\x. (jf:P->W) ((h:R->P) (y x)))) sm SUBSET
    group_carrier(FST(cohcarrier_h1 M H (ring_module (Fr:W ring))))`
  (LABEL_TAC "castsub") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "castel" MATCH_MP_TAC THEN
    USE_THEN "sma" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "modF" (fun th -> LABEL_TAC "wsub"
   (MATCH_MP SUBGROUP_OF_IMP_SUBSET (CONJUNCT1(GEN_REWRITE_RULE I
     [SUBMODULE_GEN] (ISPEC
       `IMAGE (\y:int^2^2->R. RESTRICTION (cohcarrier_gamma_h M H)
                               (\x. (jf:P->W) ((h:R->P) (y x)))) sm`
       (MATCH_MP SUBMODULE_MODULE_SPAN th)))))) THEN
  (* uf restricts to an endomorphism of the span. *)
  MP_TAC(ISPECL
   [`Fr:W ring`; `FST(cohcarrier_h1 M H (ring_module (Fr:W ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (Fr:W ring)))`;
    `IMAGE (\y:int^2^2->R. RESTRICTION (cohcarrier_gamma_h M H)
                            (\x. (jf:P->W) ((h:R->P) (y x)))) sm`;
    `uf:(int^2^2->W)->(int^2^2->W)`] MLHK_SPAN_ENDOMORPHISM) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MLRK_USE ["modF"; "homf"] (fun ths -> REWRITE_TAC ths) THEN
    X_GEN_TAC `u:int^2^2->W` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SPEC_TAC(`u:int^2^2->W`,`u:int^2^2->W`) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "comp" (fun th -> FIRST_ASSUM(fun a ->
      SUBST1_TAC(MATCH_MP th a))) THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN
    USE_THEN "castsub" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(uo:(int^2^2->R)->(int^2^2->R)) y` THEN REWRITE_TAC[] THEN
    USE_THEN "stab" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "homw" o CONJUNCT2)] THEN
  (* The statement on the product modules, in the forms of H^1. *)
  MP_TAC(ISPECL
   [`O:R ring`; `mo:R->bool`; `Ap:P ring`; `h:R->P`; `n:num`; `w:num->P`;
    `Fr:W ring`; `jf:P->W`; `cohcarrier_gamma_h M H`;
    `group_carrier(FST(cohcarrier_h1 M H (ring_module (O:R ring))))`;
    `sm:(int^2^2->R)->bool`; `uo:(int^2^2->R)->(int^2^2->R)`;
    `uf:(int^2^2->W)->(int^2^2->W)`; `a:P`; `b:P`; `z:int^2^2->W`]
   MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_CUBIC) THEN
  MLRK_USE ["hsub"; "castsub"; "wsub"] (fun ths ->
    let fo = CONJUNCTS(MATCH_MP (ISPECL
      [`M:num`; `H:int->bool`; `O:R ring`] MLHK_H1_PRODUCT_FORMS)
      (el 0 ths))
    and ff = CONJUNCTS(MATCH_MP (ISPECL
      [`M:num`; `H:int->bool`; `Fr:W ring`] MLHK_H1_PRODUCT_FORMS)
      (el 0 ths)) in
    PURE_REWRITE_TAC[el 1 fo] THEN
    PURE_REWRITE_TAC[SYM(MATCH_MP (el 6 ff) (el 1 ths))] THEN
    PURE_REWRITE_TAC[SYM(MATCH_MP (el 7 ff) (el 2 ths))] THEN
    PURE_REWRITE_TAC[SYM(el 2 ff); SYM(el 3 ff); SYM(el 4 ff)]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Matrices and representations. Two pairs of maps that agree entrywise on   *)
(* a ring agree on its matrices; a map into GL_n(kf) that agrees on G with   *)
(* the reduction of a homomorphism into GL_n(Tr) is a homomorphism.          *)
(* ------------------------------------------------------------------------- *)

let MLHK_MATRIX_MAP_FACTOR = prove
 (`!(a:A ring) (f1:A->B) (g1:B->D) (f2:A->C) (g2:C->D) (m:A^N^M).
        ring_matrix a m /\
        (!x. x IN ring_carrier a ==> g1 (f1 x) = g2 (f2 x))
        ==> ring_matrix_map g1 (ring_matrix_map f1 m) =
            ring_matrix_map g2 (ring_matrix_map f2 m)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN ASM_SIMP_TAC[]);;

let MLHK_RESIDUAL_HOM = prove
 (`!(G:H group) (Tr:E ring) (kf:K ring) (pT:E->K) (rT:H->E^N^N)
    (rbar:H->K^N^N).
        ring_homomorphism (Tr,kf) pT /\
        group_homomorphism (G,general_linear_group Tr) rT /\
        (!sg. sg IN group_carrier G ==> ring_matrix_map pT (rT sg) = rbar sg)
        ==> group_homomorphism (G,general_linear_group kf) rbar`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `\sg:H. ring_matrix_map (pT:E->K) ((rT:H->E^N^N) sg)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `sg:H` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 2. The passage from the points to the module, for classes in the  *)
(* span of the casts of a set sm of parabolic classes.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The class at one point. Th is a ring that acts on a group Mg by eT, e     *)
(* maps Mg into a set sm of parabolic classes over O and intertwines the     *)
(* images pj (T_l) with the Hecke operators T_l, l outside sp; chp is a map  *)
(* of Th into Ap; te i, c i (i < m) satisfy the extraction identity (the     *)
(* hypothesis with the sums). Then for every y of Mg the combination of the  *)
(* casts of the classes e (eT (te i) y) with the coefficients c i is a class *)
(* zc in the Ap-span of the casts of sm with the system chp (pj (T_l)); the  *)
(* Hecke operators on zc and the products chp r * zc are the expected sums.  *)
(* (The proof is that of MLRK_POINT_SUM_IDENTITY of FLT/                     *)
(* ml_aut_rungrank_q.ml, with the class taken in the span.)                  *)
(* ------------------------------------------------------------------------- *)

let MLHK_POINT_CLASS_SYSTEM = prove
 (`!N (sp:num->bool) (O:R ring) (Th:X ring) (Mg:M group) (eT:X->M->M)
    (e:M->int^2^2->R) (pj:((complex->complex)->complex->complex)->X)
    (Ap:P ring) (hAp:R->P) (chp:X->P) sm m (te:num->X) (c:num->P) y.
        ring_homomorphism (O,Ap) hAp /\ module Th (Mg,eT) /\
        sm SUBSET
        period_parabolic_homs
         (cohcarrier_gamma_h N
           (group_carrier(unit_group(integer_mod_ring N))))
         (ring_module O) /\
        (!y. y IN group_carrier Mg ==> e y IN sm) /\
        (!l y. prime l /\ ~(l IN sp) /\ y IN group_carrier Mg
               ==> e (eT (pj (heckerest N (hecke l 2))) y) =
                   cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) l
                     (ring_module O) (e y)) /\
        (!l. prime l /\ ~(l IN sp)
             ==> pj (heckerest N (hecke l 2)) IN ring_carrier Th) /\
        (!i. i < m ==> te i IN ring_carrier Th /\ c i IN ring_carrier Ap) /\
        (!y gm r.
            y IN group_carrier Mg /\
            gm IN cohcarrier_gamma_h N
              (group_carrier(unit_group(integer_mod_ring N))) /\
            r IN ring_carrier Th
            ==> ring_sum Ap {i | i < m}
                 (\i. ring_mul Ap (c i)
                        (hAp (e (eT (ring_mul Th r (te i)) y) gm))) =
                ring_mul Ap (chp r)
                 (ring_sum Ap {i | i < m}
                   (\i. ring_mul Ap (c i) (hAp (e (eT (te i) y) gm))))) /\
        y IN group_carrier Mg
        ==> ?zc. zc IN module_span Ap
                        (cohcarrier_h1 N
                          (group_carrier(unit_group(integer_mod_ring N)))
                          (ring_module Ap))
                        (IMAGE (\u. RESTRICTION
                                 (cohcarrier_gamma_h N
                                   (group_carrier(unit_group
                                     (integer_mod_ring N))))
                                 (\x. hAp (u x))) sm) /\
                 (!l. prime l /\ ~(l IN sp)
                      ==> cohcarrier_hecke_t N
                            (group_carrier(unit_group(integer_mod_ring N))) l
                            (ring_module Ap) zc =
                          SND(cohcarrier_h1 N
                               (group_carrier(unit_group(integer_mod_ring N)))
                               (ring_module Ap))
                           (chp (pj (heckerest N (hecke l 2)))) zc) /\
                 (!t h. ~(t = 0) /\
                        h IN cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N)))
                        ==> cohcarrier_hecke_t N
                              (group_carrier(unit_group(integer_mod_ring N)))
                              t (ring_module Ap) zc h =
                            ring_sum Ap {i | i < m}
                             (\i. ring_mul Ap (c i)
                                   (hAp (cohcarrier_hecke_t N
                                     (group_carrier(unit_group
                                       (integer_mod_ring N))) t
                                     (ring_module O)
                                     (e (eT (te i) y)) h)))) /\
                 (!r h. r IN ring_carrier Th /\
                        h IN cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N)))
                        ==> ring_sum Ap {i | i < m}
                             (\i. ring_mul Ap (c i)
                                   (hAp (e (eT r (eT (te i) y)) h))) =
                            ring_mul Ap (chp r) (zc h))`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom modT smp esm etl pjin tec e1 yin" THEN
  SUBGOAL_THEN
   `!i. i < m ==> (eT:X->M->M) (te i) y IN group_carrier Mg`
  (LABEL_TAC "tey") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "modT" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    USE_THEN "tec" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[MATCH_MP th a])) THEN
    USE_THEN "yin" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `O:R ring`;
    `Ap:P ring`; `hAp:R->P`; `sm:(int^2^2->R)->bool`; `m:num`; `c:num->P`;
    `\i:num. (e:M->int^2^2->R) (eT ((te:num->X) i) (y:M))`]
   MLHK_POINT_CLASS_SPAN) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ANTS_TAC THENL
   [MLRK_USE ["hom"; "smp"] (fun ths -> REWRITE_TAC ths) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "tec" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[MATCH_MP th a])) THEN
    USE_THEN "esm" MATCH_MP_TAC THEN USE_THEN "tey" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zc:int^2^2->P` (CONJUNCTS_THEN2
   (LABEL_TAC "zspan") (LABEL_TAC "zval"))) THEN
  (* The values of the classes e (eT (te i) y) lie in O. *)
  SUBGOAL_THEN
   `!i h. i < m /\
          h IN cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N)))
          ==> (e:M->int^2^2->R) (eT ((te:num->X) i) (y:M)) h IN
              ring_carrier (O:R ring)`
  (LABEL_TAC "val") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `h:int^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
      `ring_module (O:R ring)`;
      `(e:M->int^2^2->R) (eT ((te:num->X) i) (y:M))`; `h:int^2^2`]
     MLLIFT_H1_VALUES) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE;
                    RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC MLT1_PARABOLIC_IN_H1 THEN
    USE_THEN "smp" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "esm" MATCH_MP_TAC THEN USE_THEN "tey" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The Hecke operators on zc, by the formula for linear combinations. *)
  MLRK_CTX_TAC
   ["!t h. ~(t = 0) /\\ h IN cohcarrier_gamma_h N \
     (group_carrier(unit_group(integer_mod_ring N))) ==> \
     cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) t \
     (ring_module Ap) zc h = ring_sum Ap {i | i < m} (\\i. ring_mul Ap (c i) \
     (hAp (cohcarrier_hecke_t N \
     (group_carrier(unit_group(integer_mod_ring N))) t (ring_module O) \
     (e (eT (te i) y)) h)))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "comb")) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `Ap:P ring`; `hAp:R->P`; `N:num`;
      `group_carrier(unit_group(integer_mod_ring N))`; `t:num`;
      `{i:num | i < m}`; `c:num->P`;
      `\i:num. (e:M->int^2^2->R) (eT ((te:num->X) i) (y:M))`;
      `zc:int^2^2->P`] MLMU_HECKE_T_COMB) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "tec" (fun th -> FIRST_ASSUM(fun a ->
        REWRITE_TAC[MATCH_MP th a]));
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The extraction identity in the form with eT r (eT (te i) y). *)
  MLRK_CTX_TAC
   ["!r h. r IN ring_carrier Th /\\ h IN cohcarrier_gamma_h N \
     (group_carrier(unit_group(integer_mod_ring N))) ==> \
     ring_sum Ap {i | i < m} (\\i. ring_mul Ap (c i) \
     (hAp (e (eT r (eT (te i) y)) h))) = ring_mul Ap (chp r) (zc h)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "d1")) THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "zval" (fun th -> FIRST_ASSUM(fun a ->
      SUBST1_TAC(MATCH_MP th a))) THEN
    REMOVE_THEN "e1" (MP_TAC o SPECL [`y:M`; `h:int^2^2`; `r:X`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "modT" (fun th ->
      MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
    USE_THEN "tec" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[MATCH_MP th a])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* zc has the system of the point. *)
  MLRK_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> cohcarrier_hecke_t N \
     (group_carrier(unit_group(integer_mod_ring N))) l (ring_module Ap) zc = \
     SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) \
     (ring_module Ap)) (chp (pj (heckerest N (hecke l 2)))) zc"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "zeig")) THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    REWRITE_TAC[MLPT_H1_EIGEN_POINTWISE] THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "comb" (fun th -> FIRST_ASSUM(fun a -> SUBST1_TAC(MATCH_MP th
      (CONJ (MATCH_MP PRIME_IMP_NZ (ASSUME `prime l`)) a)))) THEN
    MLRK_USE ["d1"; "pjin"] (fun ths -> FIRST_ASSUM(fun a ->
      SUBST1_TAC(SYM(MATCH_MP (el 0 ths)
       (CONJ (MATCH_MP (el 1 ths)
               (CONJ (ASSUME `prime l`) (ASSUME `~((l:num) IN sp)`))) a)))))
    THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "etl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tey" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `zc:int^2^2->P` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "zspan" ACCEPT_TAC; USE_THEN "zeig" ACCEPT_TAC;
    USE_THEN "comb" ACCEPT_TAC; USE_THEN "d1" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The passage for classes in a span. The setting of MLRK_POINTS_PASSAGE: R  *)
(* an algebra over a discrete valuation ring O with points chi j into rings  *)
(* pa j and a conductor a0, (G,s) an R-module (its first nine antecedents,   *)
(* taken from its term). Further: e an additive, O-linear map of G into a    *)
(* set sm of parabolic classes over O that intertwines the images pj (T_l)   *)
(* with the Hecke operators T_l, l outside sp; q <> 0 and tq in R such that  *)
(* at every point i every class zc in the (pa i)-span of the casts of sm     *)
(* with the system chi i (pj (T_l)) has T_q zc = chi i tq zc. Then           *)
(* T_q (e x) = e (s tq x), at every element of the group.                    *)
(* ------------------------------------------------------------------------- *)

let mlhk_passage_span_tm =
  let vs,bod = strip_forall(inst [`:R`,`:A`] mlrk_passage_tm) in
  let ants = conjuncts(lhand bod) in
  if not(length vs = 12 && length ants = 16)
  then failwith "mlhk: the shape of MLRK_POINTS_PASSAGE" else
  let pvs = map (fun i -> el i vs) (0 -- 9) in
  let stop = "(group_carrier(unit_group(integer_mod_ring N)))" in
  let sgam = "(cohcarrier_gamma_h N " ^ stop ^ ")" in
  let sh1 a = "(cohcarrier_h1 N " ^ stop ^ " (ring_module " ^ a ^ "))" in
  let stn = "cohcarrier_hecke_t N " ^ stop in
  let extra = mlrk_parse_ctx pvs
   ("sm SUBSET period_parabolic_homs " ^ sgam ^ " (ring_module O) /\\ " ^
    "(!y. y IN group_carrier G ==> e y IN sm) /\\ " ^
    "(!y z. y IN group_carrier G /\\ z IN group_carrier G " ^
    "==> e (group_mul G y z) = group_mul (FST " ^ sh1 "O" ^
    ") (e y) (e z)) /\\ " ^
    "(!a y. a IN ring_carrier O /\\ y IN group_carrier G " ^
    "==> e (s (hR a) y) = SND " ^ sh1 "O" ^ " a (e y)) /\\ " ^
    "(!l y. prime l /\\ ~(l IN sp) /\\ y IN group_carrier G " ^
    "==> e (s (pj (heckerest N (hecke l 2))) y) = " ^ stn ^
    " l (ring_module O) (e y)) /\\ " ^
    "(!l. prime l /\\ ~(l IN sp) " ^
    "==> pj (heckerest N (hecke l 2)) IN ring_carrier R) /\\ " ^
    "~(q = 0) /\\ tq IN ring_carrier R /\\ " ^
    "(!i zc. i < n /\\ zc IN module_span (pa i) " ^ sh1 "(pa i)" ^
    " (IMAGE (\\u. RESTRICTION " ^ sgam ^ " (\\x. ha i (u x))) sm) /\\ " ^
    "(!l. prime l /\\ ~(l IN sp) ==> " ^ stn ^
    " l (ring_module (pa i)) zc = SND " ^ sh1 "(pa i)" ^
    " (chi i (pj (heckerest N (hecke l 2)))) zc) " ^
    "==> " ^ stn ^ " q (ring_module (pa i)) zc = SND " ^ sh1 "(pa i)" ^
    " (chi i tq) zc) " ^
    "==> !x gm. x IN group_carrier G /\\ gm IN " ^ sgam ^
    " ==> " ^ stn ^ " q (ring_module O) (e x) gm = e (s tq x) gm") in
  let eants,con = dest_imp extra in
  let fv nm = find (fun v -> fst(dest_var v) = nm) (frees extra) in
  list_mk_forall
   ([fv "N"; fv "sp"] @ pvs @ map fv ["e"; "pj"; "sm"; "q"; "tq"],
    mk_imp(list_mk_conj(map (fun i -> el i ants) (0 -- 8) @
                        conjuncts eants),con));;

let MLHK_PASSAGE_SPAN = prove
 (mlhk_passage_span_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   ["dvo"; "hom"; "pts3"; "inj"; "a0in"; "a0nz"; "cond"; "pts4"; "modG";
    "smp"; "esm"; "eadd"; "elin"; "etl"; "pjin"; "qnz"; "tqin"; "pw"]) THEN
  MAP_EVERY X_GEN_TAC [`x:M`; `gm:int^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "gmin")) THEN
  (* e maps into H^1. *)
  MLRK_CTX_TAC
   ["!y. y IN group_carrier G ==> e y IN group_carrier(FST (cohcarrier_h1 \
     N (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "eh1")) THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MLT1_PARABOLIC_IN_H1 THEN
    USE_THEN "smp" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "esm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* The O-linear maps y |-> T_q (e y) gm and y |-> e (s tq y) gm. *)
  MLRK_CTX_TAC ["N"; "O"; "R"; "hR"; "G"; "s"; "e"; "q"; "tq"; "gm"]
   (fun tms -> MP_TAC(ISPECL tms MLRK_CORNER_FUNCTIONALS)) THEN
  ANTS_TAC THENL
   [MLRK_USE ["qnz"; "modG"; "hom"; "tqin"; "gmin"; "eh1"; "eadd"; "elin"]
     (fun ths -> REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "fn")] THEN
  MLRK_CTX_TAC
   ["O"; "R"; "hR"; "n"; "pa"; "ha"; "chi"; "a0"; "G"; "s";
    "\\y. cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring \
      N))) q (ring_module O) (e y) gm";
    "\\y. e (s tq y) gm"]
   (fun tms -> MP_TAC(ISPECL tms MLRK_POINTS_PASSAGE)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `x:M`) THEN
    USE_THEN "xin" (fun th -> REWRITE_TAC[th])] THEN
  MLRK_USE ["dvo"; "hom"; "pts3"; "inj"; "a0in"; "a0nz"; "cond"; "pts4";
            "modG"; "fn"]
   (fun ths -> REWRITE_TAC ths) THEN
  (* The identity at a point i for extraction data m, w, te, c. *)
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iln") (CONJUNCTS_THEN2
   (LABEL_TAC "cl3") (LABEL_TAC "e1x"))) THEN
  MLRK_USE ["pts3"; "iln"] (fun ths ->
    LABEL_TAC "pti" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLRK_X_GEN_TAC "y0" THEN DISCH_THEN(LABEL_TAC "y0in") THEN
  MLRK_CTX_TAC
   ["N"; "sp"; "O"; "R"; "G"; "s"; "e"; "pj"; "pa i"; "ha i"; "chi i";
    "sm"; "m"; "te"; "c"; "y0"]
   (fun tms -> MP_TAC(ISPECL tms MLHK_POINT_CLASS_SYSTEM)) THEN
  ANTS_TAC THENL
   [MLRK_USE ["pti"; "modG"; "smp"; "esm"; "etl"; "pjin"; "y0in"]
     (fun ths -> REWRITE_TAC ths) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "cl3" (fun th -> FIRST_ASSUM(fun a ->
        REWRITE_TAC[MATCH_MP th a]));
      ALL_TAC] THEN
    (* the extraction identity at the functional t |-> e (s t y1) g1 *)
    MLRK_X_GEN_TAC "y1" THEN MLRK_X_GEN_TAC "g1" THEN
    MLRK_X_GEN_TAC "r1" THEN STRIP_TAC THEN
    MLRK_CTX_TAC ["N"; "O"; "R"; "hR"; "G"; "s"; "e"; "q"; "tq"; "g1"]
     (fun tms -> MP_TAC(ISPECL tms MLRK_CORNER_FUNCTIONALS)) THEN
    ANTS_TAC THENL
     [MLRK_USE ["qnz"; "modG"; "hom"; "tqin"; "eh1"; "eadd"; "elin"]
       (fun ths -> REWRITE_TAC ths) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MLRK_CTX_TAC ["O"; "R"; "hR"; "G"; "s"; "\\y. e y g1"; "y1"]
       (fun tms -> MP_TAC(ISPECL tms MLDP_MODULE_FUNCTIONAL)) THEN
      REWRITE_TAC[] THEN REWRITE_TAC[el 0 cs; el 1 cs; el 2 cs] THEN
      ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(LABEL_TAC "ef") THEN
    USE_THEN "e1x" (fun th ->
      MLRK_CTX_TAC ["\\t. e (s t y1) g1"; "r1"]
       (fun tms -> MP_TAC(ISPECL tms th))) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "zc" (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "zspan" (el 0 cs) THEN LABEL_TAC "zeig" (el 1 cs) THEN
    LABEL_TAC "comb" (el 2 cs) THEN LABEL_TAC "d1" (el 3 cs))) THEN
  (* The hypothesis at the point: T_q zc = chi i tq zc; both sides at gm are *)
  (* the two sums.                                                           *)
  MLRK_USE ["pw"; "iln"; "zspan"; "zeig"] (fun ths ->
    MP_TAC(MATCH_MP (el 0 ths) (end_itlist CONJ (tl ths)))) THEN
  REWRITE_TAC[MLPT_H1_EIGEN_POINTWISE] THEN
  DISCH_THEN(MP_TAC o SPEC `gm:int^2^2`) THEN
  USE_THEN "gmin" (fun th -> REWRITE_TAC[th]) THEN
  MLRK_USE ["comb"; "qnz"; "gmin"] (fun ths ->
    SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLRK_USE ["d1"; "tqin"; "gmin"] (fun ths ->
    SUBST1_TAC(SYM(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))))) THEN
  DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 3. The corner of an idempotent splitting of the operator          *)
(* subalgebra of H^1(Gamma_0(N), O).                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Hecke data of level N (MLT1_HECKEDATA) and the structure of their     *)
(* operator subalgebra (COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE), in    *)
(* the form with H^1 as it occurs in a corner realization. The conjuncts:    *)
(* 0 H^1 is a module; 1 the operators of the generators are endomorphisms;   *)
(* 2 they commute; 3 to 7 the ring operations; 8 the elements are            *)
(* endomorphisms; 9 they map H^1 into itself; 10 the scalars and 11 the      *)
(* operators of the generators are elements.                                 *)
(* ------------------------------------------------------------------------- *)

let MLHK_TT_STRUCTURE =
  let th0 = ISPECL
   [`O:R ring`;
    `FST(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring)))`;
    `SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring)))`;
    `cohcarrier_gens N sp`;
    `cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module (O:R ring))`]
   COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE in
  let hd = UNDISCH(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`]
                     MLT1_HECKEDATA) in
  GENL [`N:num`; `sp:num->bool`; `O:R ring`]
   (DISCH `~(N = 0)` (REWRITE_RULE[PAIR] (CONJ hd (MP th0 hd))));;

(* ------------------------------------------------------------------------- *)
(* The corner of an idempotent of the splitting is a submodule of H^1.       *)
(* ------------------------------------------------------------------------- *)

let MLHK_CORNER_SUBMODULE = prove
 (`!N (sp:num->bool) (O:R ring) n es ms i0.
        ~(N = 0) /\
        ihara_idempotent_splitting
         (cohcarrier_heckedata_op_subalgebra O
           (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O))
           (cohcarrier_gens N sp)
           (cohcarrier_op_family N
             (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O))) n es ms /\
        i0 < n
        ==> submodule O
             (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
               (ring_module O))
             (IMAGE (es i0)
               (group_carrier(FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (ring_module O)))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "n0 split i0n" THEN
  MLRK_USE ["n0"; "split"; "i0n"] (fun ths ->
    let cs = CONJUNCTS(MP (ISPECL [`N:num`; `sp:num->bool`; `O:R ring`]
                MLHK_TT_STRUCTURE) (el 0 ths)) in
    let esin = CONJUNCT1(MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
                 [ihara_idempotent_splitting] (el 1 ths))) (el 2 ths)) in
    MP_TAC(MATCH_MP SUBMODULE_GROUP_IMAGE_GEN
      (CONJ (el 0 cs) (CONJ (el 0 cs) (MATCH_MP (el 8 cs) esin))))) THEN
  REWRITE_TAC[group_image]);;

(* ------------------------------------------------------------------------- *)
(* The context of a corner realization. With the hypotheses on the level and *)
(* the nineteen clauses of the corner as labelled assumptions (the labels of *)
(* mlhk_lab_ant0, mlhk_lab_corner), the tactic adds: the facts of ML_T1_RING *)
(* on the local algebra ("resT" its residue map, "homHT" the structure map,  *)
(* "noeT", "adicT", "homPJ" the projection of the Hecke algebra, "mone" the  *)
(* module is not 0); e maps into the corner ("esm"), is additive ("eadd",    *)
(* "eid"), O-linear ("elin") and injective ("einj"); the corner is a         *)
(* submodule ("csub"); the images of the T_l lie in the local algebra        *)
(* ("pjin"); the residue field ("maxO", "fldk", "pinO", "plp").              *)
(* ------------------------------------------------------------------------- *)

let MLHK_CORNER_SETUP_TAC : tactic =
  MLRK_USE
   ["n0"; "primes"; "dvro"; "ch0"; "res"; "adic"; "theta"; "tbk"; "tht";
    "pl0"; "l0sp"; "l0c"; "l0ne"; "ial"]
   (fun ths ->
     let cs = CONJUNCTS(MATCH_MP ML_T1_RING (end_itlist CONJ ths)) in
     LABEL_TAC "resT" (el 0 cs) THEN LABEL_TAC "homHT" (el 1 cs) THEN
     LABEL_TAC "noeT" (el 3 cs) THEN LABEL_TAC "adicT" (el 4 cs) THEN
     LABEL_TAC "homPJ" (el 6 cs) THEN LABEL_TAC "mone" (el 8 cs)) THEN
  USE_THEN "eiso" (fun th ->
    let mh = MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th in
    let gh = REWRITE_RULE[FST]
              (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN mh) in
    LABEL_TAC "ecar"
     (REWRITE_RULE[FST] (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER mh)) THEN
    LABEL_TAC "eadd" (REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED]
      (MATCH_MP GROUP_HOMOMORPHISM_MUL gh)) THEN
    LABEL_TAC "eid" (REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED]
      (MATCH_MP GROUP_HOMOMORPHISM_OF_ID gh)) THEN
    LABEL_TAC "einj" (REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED]
      (CONJUNCT2(GEN_REWRITE_RULE I [GROUP_MONOMORPHISM_ALT]
        (MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM
          (REWRITE_RULE[FST] (CONJUNCT2(GEN_REWRITE_RULE I
            [MODULE_ISOMORPHISM_GEN] th))))))) THEN
    LABEL_TAC "elin" (REWRITE_RULE[FST; SND]
      (CONJUNCT2(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] mh)))) THEN
  MLRK_USE ["n0"; "split"; "i0n"] (fun ths ->
    let sub = MATCH_MP MLHK_CORNER_SUBMODULE (end_itlist CONJ ths) in
    LABEL_TAC "csub" sub THEN
    LABEL_TAC "ccar" (MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
      (CONJUNCT1(GEN_REWRITE_RULE I [SUBMODULE_GEN] sub)))) THEN
  USE_THEN "ccar" (fun th ->
    USE_THEN "ecar" (LABEL_TAC "esm" o REWRITE_RULE[th])) THEN
  MLRK_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> (hecke_local_projection O \
     (gamma0_hecke_algebra N sp) k pl theta) (heckerest N (hecke l 2)) IN \
     ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl \
     theta)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "pjin")) THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "homPJ" (fun th -> MATCH_MP_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
    MP_TAC(SPECL [`N:num`; `sp:num->bool`; `l:num`] MLT1_TTL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MLT1_TTL_CARRIER THEN USE_THEN "primes" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "res" (fun th ->
    LABEL_TAC "maxO" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th) THEN
    LABEL_TAC "fldk" (MATCH_MP RESIDUE_MAP_FIELD th)) THEN
  SUBGOAL_THEN `ring_of_num (O:R ring) p IN ring_kernel (O,(k:K ring)) pl`
  (LABEL_TAC "pinO") THENL
   [USE_THEN "res" (fun th -> REWRITE_TAC
     [CONJUNCT2(GEN_REWRITE_RULE I [residue_map] th)]) THEN
    USE_THEN "pnu" (fun th ->
      REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM; th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(pl:R->K) (ring_of_num O p) = ring_0 k`
  (LABEL_TAC "plp") THENL
   [USE_THEN "pinO" MP_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC];;

(* ========================================================================= *)
(* Section 4. (T2) ML_T1_CORNER_PASSAGE and (T1) ML_T1_CORNER_POINT_OCCURS.  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (T2): an element tq of the local algebra Th acts on the module of a       *)
(* corner realization as T_q if, at every point of a family of points of Th  *)
(* with the three clauses of GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS, every class  *)
(* of the system of the point in the span of the casts of the corner has     *)
(* T_q zc = chi i tq zc. It is MLHK_PASSAGE_SPAN at the corner.              *)
(* ------------------------------------------------------------------------- *)

let ML_T1_CORNER_PASSAGE = prove
 (mlhk_t2_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_corner @
    ["pq"; "tqin"; "pts1"; "pts2"; "pts3"; "pw"])) THEN
  MLHK_CORNER_SETUP_TAC THEN
  USE_THEN "pq" (LABEL_TAC "qnz" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "pp" (LABEL_TAC "pnz" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "pts3" (X_CHOOSE_THEN `a0:R` (CONJUNCTS_THEN2 (LABEL_TAC "a0in")
   (CONJUNCTS_THEN2 (LABEL_TAC "a0nz") (LABEL_TAC "cond")))) THEN
  (* The two clauses on the points in the form of the passage. *)
  MLRK_CTX_TAC
   ["!j. j < np ==> ring_homomorphism (O,pa j) (ha j) /\\ \
     ring_homomorphism (hecke_local_algebra O (gamma0_hecke_algebra N sp) k \
     pl theta,pa j) (chi j) /\\ (!c. c IN ring_carrier O ==> chi j \
     (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) = \
     ha j c)";
    "!j. j < np ==> DVR (pa j) /\\ finite_algebra (O,pa j) (ha j) /\\ \
     (!c. c IN ring_carrier O /\\ ha j c = ring_0 (pa j) ==> c = ring_0 O) \
     /\\ (!c. c IN ring_carrier O /\\ ring_unit (pa j) (ha j c) ==> \
     ring_unit O c)"]
   (fun tms -> SUBGOAL_THEN (list_mk_conj tms)
     (CONJUNCTS_THEN2 (LABEL_TAC "p3") (LABEL_TAC "p4"))) THENL
   [CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pts1" (fun th -> FIRST_ASSUM(fun a ->
      STRIP_ASSUME_TAC(MATCH_MP th a))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:R` THEN STRIP_TAC THEN
    MLRK_CTX_TAC ["O"; "pa j"; "ring_kernel (O,k) pl"; "p"; "ha j"; "c"]
     (fun tms -> MATCH_MP_TAC(ISPECL tms
       DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The passage. *)
  MLRK_CTX_TAC
   ["N"; "sp"; "O";
    "hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta";
    "hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta";
    "np"; "pa"; "ha"; "chi"; "a0";
    "FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring \
      N))) sp k pl thetabar)";
    "eT"; "e";
    "hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta";
    "IMAGE (es i0) (group_carrier (FST (cohcarrier_h1 N \
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))";
    "q"; "tq"]
   (fun tms -> MP_TAC(ISPECL tms MLHK_PASSAGE_SPAN)) THEN
  ANTS_TAC THENL
   [MLRK_USE
     ["dvro"; "homHT"; "p3"; "pts2"; "a0in"; "a0nz"; "cond"; "p4"; "modT";
      "cpar"; "esm"; "eadd"; "elin"; "etl"; "pjin"; "qnz"; "tqin"; "pw"]
     (fun ths -> ACCEPT_TAC(end_itlist CONJ ths));
    DISCH_THEN(LABEL_TAC "main")] THEN
  (* The two classes agree at every element of the group. *)
  MLRK_X_GEN_TAC "x" THEN DISCH_THEN(LABEL_TAC "xin") THEN
  MLRK_USE ["modT"; "tqin"; "xin"] (fun ths -> LABEL_TAC "txin"
   (MATCH_MP (MATCH_MP MODULE_SMUL (el 0 ths))
     (CONJ (el 1 ths) (el 2 ths)))) THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC
   `cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N)))`
  THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLPT_PARABOLIC_HOMS_EXTENSIONAL THEN
    EXISTS_TAC `O:R ring` THEN
    USE_THEN "cpar" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "esm" MATCH_MP_TAC THEN USE_THEN "txin" ACCEPT_TAC;
    REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `gm:int^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "main" MATCH_MP_TAC THEN
    USE_THEN "xin" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* (T2) as a rule, for its uses below: from the assumptions with the labels  *)
(* of the hypotheses on the level and of the corner, the three clauses of    *)
(* the points ("pts1", "pts2", "pts3"), and theorems for "prime q", "tq in   *)
(* Th" and the hypothesis at the points, the conclusion of (T2).             *)
(* ------------------------------------------------------------------------- *)

let MLHK_PASSAGE_THEN (pqth:thm) (tqth:thm) (pwth:thm) (ttac:thm_tactic)
    : tactic =
  MLRK_USE
   (mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_corner @
    ["pts1"; "pts2"; "pts3"])
   (fun ths ->
     let hs,ps = chop_list 38 ths in
     ttac(MATCH_MP ML_T1_CORNER_PASSAGE
       (end_itlist CONJ (hs @ [pqth; tqth; end_itlist CONJ ps; pwth]))));;

(* The points of the local algebra, as labelled assumptions. *)

let MLHK_POINTS_TAC : tactic =
  MLRK_USE ["dvro"; "res"; "adic"; "fink"; "ch0"; "n0"; "primes"; "theta"]
   (fun ths -> MP_TAC(MATCH_MP GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS
     (end_itlist CONJ ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `np:num` (MLRK_X_CHOOSE_THEN "pa"
   (MLRK_X_CHOOSE_THEN "ha" (MLRK_X_CHOOSE_THEN "chi" (CONJUNCTS_THEN2
     (LABEL_TAC "pts1") (CONJUNCTS_THEN2 (LABEL_TAC "pts2")
       (LABEL_TAC "pts3")))))));;

(* ------------------------------------------------------------------------- *)
(* (T1): some point of the local algebra has a nonzero class of its system   *)
(* in the span of the casts of the corner. Otherwise (T2) applies to every   *)
(* tq at q = 2 (both sides of its hypothesis are 0), so 0 and 1 of Th act    *)
(* alike on the module, which is not 0.                                      *)
(* ------------------------------------------------------------------------- *)

let mlhk_t1_zero =
  let i = `i:num` in
  let at t = vsubst [mk_comb(mlhk_pa,i),mlhk_Ap; mk_comb(mlhk_ha,i),mlhk_hAp;
                     mk_comb(mlhk_chi,i),mlhk_chp] t in
  list_mk_forall([i; mlhk_zc],
    mk_imp(list_mk_conj [mk_binary "<" (i,mlhk_np); at mlhk_zin;
                         at mlhk_zeig],
           at (dest_neg mlhk_zne)));;
let mlhk_t1_pw =
  mk_forall(mlhk_tq,
    mk_imp(mlhk_tq_in,vsubst [`2`,mlhk_q] mlhk_pass_pt));;

let ML_T1_CORNER_POINT_OCCURS = prove
 (mlhk_t1_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_corner)) THEN
  MLHK_CORNER_SETUP_TAC THEN MLHK_POINTS_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "none") THEN
  (* Every class of the system of a point in the span is 0. *)
  SUBGOAL_THEN mlhk_t1_zero (LABEL_TAC "zero") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; mlhk_zc] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "none" MP_TAC THEN REWRITE_TAC[] THEN
    MLRK_CTX_TAC ["pa i"; "ha i"; "chi i"; "zc"]
     (fun tms -> MAP_EVERY EXISTS_TAC tms) THEN
    USE_THEN "pts1" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[MATCH_MP th a])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* So the hypothesis of (T2) holds at q = 2 for every tq. *)
  SUBGOAL_THEN mlhk_t1_pw (LABEL_TAC "pwall") THENL
   [X_GEN_TAC mlhk_tq THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`i:num`; mlhk_zc] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      USE_THEN "zero" (fun z -> SUBST1_TAC(MATCH_MP z th))) THEN
    USE_THEN "pts1" (fun th -> FIRST_ASSUM(fun a ->
      LABEL_TAC "chom" (el 6 (CONJUNCTS(MATCH_MP th a))))) THEN
    MLRK_CTX_TAC ["pa i"]
     (fun tms ->
       let r = hd tms in
       let hsub = ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF in
       let md = MATCH_MP MODULE_COHCARRIER_H1
                 (CONJ hsub (ISPEC r MODULE_RING_MODULE)) in
       let th = MATCH_MP (ISPEC r MLLIFT_HECKE_T_HOMOMORPHISM)
                 (CONJ (ARITH_RULE `~(2 = 0)`) hsub) in
       REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_OF_ID
         (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)] THEN
       CONV_TAC SYM_CONV THEN
       MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID_GEN md)) THEN
    USE_THEN "chom" (fun th -> MATCH_MP_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* 0 and 1 of the local algebra act as T_2: every element of the module   *)
  (* is 0.                                                                   *)
  USE_THEN "mone" MP_TAC THEN REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING] THEN
  MLRK_X_GEN_TAC "x" THEN
  EQ_TAC THENL
   [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]] THEN
  DISCH_THEN(LABEL_TAC "xin") THEN
  USE_THEN "pwall" (fun pw ->
    MLRK_CTX_TAC
     ["ring_0 (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta)";
      "ring_1 (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta)"]
     (fun tms ->
       let p0 = MP (SPEC (el 0 tms) pw) (ISPEC (rand(el 0 tms)) RING_0)
       and p1 = MP (SPEC (el 1 tms) pw) (ISPEC (rand(el 1 tms)) RING_1) in
       MLHK_PASSAGE_THEN PRIME_2 (ISPEC (rand(el 0 tms)) RING_0) p0
        (LABEL_TAC "ta") THEN
       MLHK_PASSAGE_THEN PRIME_2 (ISPEC (rand(el 1 tms)) RING_1) p1
        (LABEL_TAC "tb"))) THEN
  MLRK_USE ["ta"; "tb"; "modT"; "xin"; "eid"; "einj"] (fun ths ->
    let xin = el 3 ths in
    let z0 = MATCH_MP (MATCH_MP MODULE_0_SMUL (el 2 ths)) xin
    and z1 = MATCH_MP (MATCH_MP MODULE_1_SMUL (el 2 ths)) xin in
    let ea = REWRITE_RULE[z0; el 4 ths] (MATCH_MP (el 0 ths) xin)
    and eb = REWRITE_RULE[z1] (MATCH_MP (el 1 ths) xin) in
    ACCEPT_TAC(MATCH_MP (el 5 ths) (CONJ xin (TRANS eb (SYM ea))))));;

(* ========================================================================= *)
(* Section 5. The operators U_t at a point: (T3) ML_T1_CORNER_UQ_AT_POINT.   *)
(* ========================================================================= *)

let MLHK_RING_NEG1_SQ = RING_RULE
 `!(r:A ring).
        ring_mul r (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)) =
        ring_1 r`;;

(* ------------------------------------------------------------------------- *)
(* A class z with T_l z = w z for a scalar w of square 1 has T_l (T_l z) =   *)
(* z.                                                                        *)
(* ------------------------------------------------------------------------- *)

let MLHK_EIGEN_SQUARE = prove
 (`!(r:B ring) M (H:int->bool) l z w.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        z IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
        w IN ring_carrier r /\ ring_mul r w w = ring_1 r /\
        cohcarrier_hecke_t M H l (ring_module r) z =
        SND(cohcarrier_h1 M H (ring_module r)) w z
        ==> cohcarrier_hecke_t M H l (ring_module r)
             (cohcarrier_hecke_t M H l (ring_module r) z) = z`,
  REPEAT GEN_TAC THEN INTRO_TAC "lnz hsub zin win wsq eig" THEN
  MLRK_USE ["lnz"; "hsub"] (fun ths ->
    let thom = MATCH_MP (ISPEC `r:B ring` MLLIFT_HECKE_T_HOMOMORPHISM)
                (CONJ (el 0 ths) (el 1 ths)) in
    let md = MATCH_MP MODULE_COHCARRIER_H1
              (CONJ (el 1 ths) (ISPEC `r:B ring` MODULE_RING_MODULE)) in
    LABEL_TAC "lin"
     (CONJUNCT2(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] thom)) THEN
    LABEL_TAC "mm" (MATCH_MP MODULE_MUL_SMUL_GEN md) THEN
    LABEL_TAC "m1" (MATCH_MP MODULE_1_SMUL_GEN md)) THEN
  USE_THEN "eig" SUBST1_TAC THEN
  MLRK_USE ["lin"; "win"; "zin"] (fun ths ->
    SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  USE_THEN "eig" SUBST1_TAC THEN
  MLRK_USE ["mm"; "win"; "zin"] (fun ths ->
    SUBST1_TAC(SYM(MATCH_MP (el 0 ths)
      (CONJ (el 1 ths) (CONJ (el 1 ths) (el 2 ths)))))) THEN
  USE_THEN "wsq" SUBST1_TAC THEN
  MLRK_USE ["m1"; "zin"] (fun ths ->
    ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths))));;

(* ------------------------------------------------------------------------- *)
(* The sign at a prime t that divides the level N exactly once and divides   *)
(* the level M0 of the newform of a system (ML_DSCALAR of FLT/               *)
(* ml_aut_mult.ml, for a system with values in a domain Ap with field of     *)
(* fractions Fr): U_t is the scalar u = a_t(f0), 1 or -1 in Ap, on every     *)
(* parabolic class over Fr of the system.                                    *)
(* ------------------------------------------------------------------------- *)

let MLHK_UQ_SIGN_AT_POINT = prove
 (`!N (sp:num->bool) (Ap:P ring) (Fr:W ring) (jf:P->W) (c:num->P)
    M0 f0 e0 t.
        ~(N = 0) /\ FINITE sp /\ (!q. prime q /\ q divides N ==> q IN sp) /\
        field_of_fractions (Ap,Fr) jf /\ ring_char Ap = 0 /\
        M0 divides N /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
        gamma0_normalized_eigenform M0 2 f0 /\
        ring_monomorphism
         (subring_generated complex_ring
           {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
            ~(l IN sp)},
          Ap) e0 /\
        (!l. prime l /\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = c l) /\
        prime t /\ t divides M0 /\ ~(t EXP 2 divides N)
        ==> ?u. u IN ring_carrier Ap /\ ring_mul Ap u u = ring_1 Ap /\
                ((qcoefficient (&1) f0 t = Cx(&1) /\ u = ring_1 Ap) \/
                 (qcoefficient (&1) f0 t = --Cx(&1) /\
                  u = ring_neg Ap (ring_1 Ap))) /\
                !z. z IN period_parabolic_homs
                          (cohcarrier_gamma_h N
                            (group_carrier(unit_group(integer_mod_ring N))))
                          (ring_module Fr) /\
                    (!l. prime l /\ ~(l IN sp)
                         ==> cohcarrier_hecke_t N
                               (group_carrier(unit_group(integer_mod_ring N)))
                               l (ring_module Fr) z =
                             SND(cohcarrier_h1 N
                                  (group_carrier(unit_group
                                    (integer_mod_ring N)))
                                  (ring_module Fr)) (jf (c l)) z)
                    ==> cohcarrier_hecke_t N
                          (group_carrier(unit_group(integer_mod_ring N))) t
                          (ring_module Fr) z =
                        SND(cohcarrier_h1 N
                             (group_carrier(unit_group(integer_mod_ring N)))
                             (ring_module Fr)) (jf u) z`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "n0 finsp primes frac chA m0 nf q1 eig mono eval pt tm0 tsq" THEN
  USE_THEN "frac" (fun th ->
    let cs = CONJUNCTS(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th) in
    LABEL_TAC "fldF" (el 1 cs) THEN LABEL_TAC "monoF" (el 2 cs) THEN
    LABEL_TAC "homF" (el 3 cs)) THEN
  MLRK_USE ["monoF"; "chA"] (fun ths -> LABEL_TAC "chF"
    (TRANS (SYM(MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE (el 0 ths)))
           (el 1 ths))) THEN
  MLRK_USE ["mono"; "monoF"] (fun ths -> LABEL_TAC "monoe"
    (MATCH_MP RING_MONOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  USE_THEN "homF" (fun th ->
    LABEL_TAC "j1" (MATCH_MP RING_HOMOMORPHISM_1 th) THEN
    LABEL_TAC "jn" (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG th)
                     (ISPEC `Ap:P ring` RING_1))) THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   [`N:num`; `sp:num->bool`; `Fr:W ring`;
    `\l:num. (jf:P->W) ((c:num->P) l)`; `M0:num`; `f0:complex->complex`;
    `(jf:P->W) o (e0:complex->P)`; `t:num`] ML_DSCALAR)) THEN
  ANTS_TAC THENL
   [MLRK_USE
     ["n0"; "finsp"; "primes"; "fldF"; "chF"; "m0"; "nf"; "q1"; "eig";
      "monoe"; "pt"; "tm0"; "tsq"]
     (fun ths -> REWRITE_TAC ths) THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    AP_TERM_TAC THEN USE_THEN "eval" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:W`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dsc"))) THEN
  DISCH_THEN(DISJ_CASES_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "sg") (LABEL_TAC "veq"))) THENL
   [EXISTS_TAC `ring_1 (Ap:P ring)`;
    EXISTS_TAC `ring_neg (Ap:P ring) (ring_1 Ap)`] THEN
  REWRITE_TAC[RING_1; MLHK_RING_NEG1_SQ] THEN
  SIMP_TAC[RING_NEG; RING_1; RING_MUL_LID] THEN
  USE_THEN "sg" (fun th -> REWRITE_TAC[th]) THEN
  MLRK_USE ["j1"; "jn"] (fun ths -> REWRITE_TAC ths) THEN
  USE_THEN "veq" (fun th ->
    USE_THEN "dsc" (ACCEPT_TAC o REWRITE_RULE[th])));;

(* ------------------------------------------------------------------------- *)
(* U_t on the corner at a prime t of the level with residual eigenvalue 0.   *)
(* The hypotheses are those of a corner realization on the splitting and on  *)
(* the character pik (taken from its clauses), t a prime that divides N and  *)
(* thetabar (INL t) = 0. Then U_t maps the corner into itself and is         *)
(* topologically nilpotent on it: the restriction of U_t lies in the maximal *)
(* ideal ms i0 of the splitting (it is the kernel of the character:          *)
(* MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL), and MLRR_CORNER_TOPNILPOTENT        *)
(* (FLT/ml_p_topnil.ml) applies.                                             *)
(* ------------------------------------------------------------------------- *)

let mlhk_topnil_tm =
  let vs = map mlhk_var
    ["N"; "sp"; "O"; "k"; "pl"; "thetabar"; "n"; "es"; "ms"; "i0"; "pik"] in
  let hy = map (fun i -> el i mlhk_ant0) [0; 2; 4; 5] @
           map (fun i -> el i mlhk_corner) [4; 5; 6; 7; 8] in
  let extra = mlrk_parse_ctx vs
   ("prime t /\\ t divides N /\\ thetabar (INL t) = ring_0 k ==> " ^
    "(!y. y IN " ^ mlhk_s_cor ^ " ==> " ^ mlhk_s_tn ^
    " t (ring_module O) y IN " ^ mlhk_s_cor ^ ") /\\ " ^
    "(!y j. y IN " ^ mlhk_s_cor ^ " ==> ?d. ITER d (" ^ mlhk_s_tn ^
    " t (ring_module O)) y IN module_ideal_pow O " ^ mlhk_s_h1 "O" ^
    " (ring_kernel (O,k) pl) j)") in
  let ea,con = dest_imp extra in
  let tv = find (fun v -> fst(dest_var v) = "t") (frees extra) in
  list_mk_forall(vs @ [tv],mk_imp(list_mk_conj(hy @ conjuncts ea),con));;

let MLHK_CORNER_UQ_TOPNILPOTENT = prove
 (mlhk_topnil_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   ["n0"; "dvro"; "res"; "adic"; "split"; "i0n"; "pikh"; "pikc"; "pikg";
    "pt"; "tdiv"; "tb0"]) THEN
  (* The operator subalgebra and its action on H^1. *)
  USE_THEN "n0" (fun th ->
    let cs = CONJUNCTS(MP (ISPECL [`N:num`; `sp:num->bool`; `O:R ring`]
                MLHK_TT_STRUCTURE) th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
     ["modH",0; "ophom",1; "opcomm",2; "rmul",7; "elcar",9; "scal",10;
      "gen",11]) THEN
  USE_THEN "split" (fun th -> USE_THEN "i0n" (fun i0n ->
    LABEL_TAC "esin" (CONJUNCT1(MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
      [ihara_idempotent_splitting] th)) i0n)))) THEN
  USE_THEN "res" (fun th ->
    LABEL_TAC "maxO" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th) THEN
    LABEL_TAC "fldk" (MATCH_MP RESIDUE_MAP_FIELD th)) THEN
  USE_THEN "dvro" (fun th ->
    let th' = GEN_REWRITE_RULE I [DVR] th in
    LABEL_TAC "locO" (CONJUNCT1(CONJUNCT2 th')) THEN
    LABEL_TAC "noeO" (MATCH_MP PID_IMP_NOETHERIAN_RING (CONJUNCT1 th')))
  THEN
  USE_THEN "pt" (LABEL_TAC "tnz" o MATCH_MP PRIME_IMP_NZ) THEN
  (* U_t: its restriction is an element; U_t maps H^1 to itself. *)
  MLRK_USE ["gen"; "pt"; "tdiv"] (fun ths ->
    LABEL_TAC "uin" (REWRITE_RULE[COHCARRIER_OP_FAMILY]
     (MATCH_MP (el 0 ths)
       (MATCH_MP (CONJUNCT1(CONJUNCT2(SPECL [`N:num`; `sp:num->bool`]
          MLLIFT_GENS))) (CONJ (el 1 ths) (el 2 ths)))))) THEN
  USE_THEN "tnz" (fun th -> LABEL_TAC "ust"
   (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
     (MATCH_MP (ISPEC `O:R ring` MLLIFT_HECKE_T_HOMOMORPHISM)
       (CONJ th (ISPEC `unit_group(integer_mod_ring N)`
                   CARRIER_SUBGROUP_OF))))) THEN
  (* U_t commutes with the idempotent on H^1. *)
  MLRK_CTX_TAC
   ["!v. v IN group_carrier (FST (cohcarrier_h1 N \
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) ==> \
     cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) t \
     (ring_module O) (es i0 v) = es i0 (cohcarrier_hecke_t N \
     (group_carrier(unit_group(integer_mod_ring N))) t (ring_module O) v)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "comm")) THENL
   [X_GEN_TAC `v:int^2^2->R` THEN DISCH_TAC THEN
    MLRK_USE ["elcar"; "esin"] (fun ths -> FIRST_ASSUM(fun a ->
      ASSUME_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) a)))) THEN
    MLRK_USE ["uin"; "esin"] (fun ths -> MP_TAC(MATCH_MP RING_MUL_SYM
      (CONJ (el 0 ths) (el 1 ths)))) THEN
    USE_THEN "rmul" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `v:int^2^2->R`) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `v:int^2^2->R` THEN
    DISCH_TAC THEN
    USE_THEN "comm" (fun th -> FIRST_ASSUM(fun a ->
      SUBST1_TAC(MATCH_MP th a))) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    USE_THEN "ust" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* The restriction of U_t lies in the maximal ideal ms i0. *)
  SUBGOAL_THEN
   `!y. y IN ring_carrier (k:K ring)
        ==> ?c. c IN ring_carrier (O:R ring) /\ (pl:R->K) c = y`
  (LABEL_TAC "plsurj") THENL
   [USE_THEN "res" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_epimorphism] o CONJUNCT1 o
      GEN_REWRITE_RULE I [residue_map]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "split" (fun sp ->
    let tt = hd(snd(strip_comb(concl sp))) in
    MLRK_CTX_TAC ["n"; "es"; "ms"; "i0"; "k"; "pik"]
     (fun tms -> MP_TAC(ISPECL (tt::tms)
        MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL))) THEN
  MLRK_USE ["split"; "i0n"; "fldk"; "pikh"] (fun ths -> REWRITE_TAC ths) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    USE_THEN "plsurj" (fun th -> FIRST_ASSUM(fun a ->
      X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC (MATCH_MP th a))) THEN
    MLRK_USE ["scal"; "pikc"] (fun ths -> FIRST_ASSUM(fun a ->
      let sc = MATCH_MP (el 0 ths) a in
      EXISTS_TAC (rand(rator(concl sc))) THEN
      REWRITE_TAC[sc; MATCH_MP (el 1 ths) a])) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "mseq")] THEN
  MLRK_CTX_TAC
   ["RESTRICTION (group_carrier (FST (cohcarrier_h1 N \
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) \
     (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) \
     t (ring_module O)) IN ms i0"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "uims")) THENL
   [USE_THEN "mseq" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "uin" (fun th -> REWRITE_TAC[th]) THEN
    MLRK_USE ["pikg"; "pt"; "tdiv"; "tb0"] (fun ths ->
      let tg = MATCH_MP (CONJUNCT1(CONJUNCT2(SPECL
                 [`N:num`; `sp:num->bool`] MLLIFT_GENS)))
                 (CONJ (el 1 ths) (el 2 ths)) in
      ACCEPT_TAC(TRANS (REWRITE_RULE[COHCARRIER_OP_FAMILY]
                         (MATCH_MP (el 0 ths) tg)) (el 3 ths)));
    ALL_TAC] THEN
  REMOVE_THEN "mseq" (K ALL_TAC) THEN
  (* The scalars as a homomorphism into the operator subalgebra; H^1 as a   *)
  (* module over it; H^1 is finitely generated over O.                      *)
  MLRK_USE ["modH"; "ophom"; "opcomm"; "split"; "i0n"] (fun ths ->
    let args =
     [`O:R ring`;
      `FST(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module (O:R ring)))`;
      `SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module (O:R ring)))`;
      `cohcarrier_gens N sp`;
      `cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring))`] in
    LABEL_TAC "schom" (MATCH_MP (REWRITE_RULE[PAIR]
      (ISPECL args MLT1C_HML_OP_SUBALGEBRA_SCALAR_HOM))
      (end_itlist CONJ [el 0 ths; el 1 ths; el 2 ths])) THEN
    MLRK_CTX_TAC ["n"; "es"; "ms"; "i0"] (fun tms ->
      LABEL_TAC "modTT" (el 1 (CONJUNCTS(MATCH_MP (REWRITE_RULE[PAIR]
        (ISPECL (args @ tms) MLT1C_HML_CORNER_LOCALIZED))
        (end_itlist CONJ ths)))))) THEN
  MLRK_USE ["n0"; "dvro"; "res"; "adic"] (fun ths -> LABEL_TAC "fgH"
   (CONJUNCT1(MATCH_MP MLT1_H1_BASIS (end_itlist CONJ ths)))) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `v:int^2^2->R` THEN DISCH_THEN(LABEL_TAC "vin") THEN
  X_GEN_TAC `j:num` THEN
  MLRK_USE ["elcar"; "esin"; "vin"] (fun ths -> LABEL_TAC "evin"
   (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLRK_USE ["split"; "schom"; "uin"] (fun ths ->
    let tt = hd(snd(strip_comb(concl(el 0 ths)))) in
    let hb = rand(concl(el 1 ths)) in
    let ut = rand(rator(concl(el 2 ths))) in
    MLRK_CTX_TAC
     ["O"; "ring_kernel (O,k) pl";
      "FST (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) \
        (ring_module O))";
      "SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) \
        (ring_module O))";
      "n"; "es"; "ms"; "i0"; "v"]
     (fun tms -> MP_TAC(ISPECL
       [el 0 tms; el 1 tms; tt; hb; el 2 tms; el 3 tms; el 4 tms; el 5 tms;
        el 6 tms; el 7 tms; ut; el 8 tms] MLRR_CORNER_TOPNILPOTENT))) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MLRK_USE
     ["locO"; "noeO"; "maxO"; "schom"; "modH"; "modTT"; "fgH"; "split";
      "i0n"; "uin"; "vin"; "uims"]
     (fun ths -> REWRITE_TAC ths) THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:num` o SPEC `j:num`) THEN
  EXISTS_TAC `d:num` THEN
  MLRK_USE ["split"; "uin"] (fun ths ->
    let tt = hd(snd(strip_comb(concl(el 0 ths)))) in
    let ur = rand(rator(concl(el 1 ths))) in
    MLRK_CTX_TAC ["d"; "es i0 v"] (fun tms ->
      MP_TAC(ISPECL [tt; rand(rand(rator ur)); rand ur; el 0 tms; el 1 tms]
        MLHK_RING_POW_ITER))) THEN
  MLRK_USE ["modTT"; "uin"; "ust"; "evin"] (fun ths -> REWRITE_TAC ths) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* U_t is 0 at a prime t with t^2 || N on the classes of a system in the     *)
(* span of the casts of the corner. Hypotheses: those of a corner            *)
(* realization on the level, O, the splitting and the character (taken from  *)
(* its clauses); Ap a discrete valuation ring of characteristic 0, finite    *)
(* over O through hAp, with field of fractions (Fr, jf); a newform (M0, f0,  *)
(* e0) with e0 (a_l(f0)) = c l in Ap; t <> p and thetabar (INL t) = 0. On    *)
(* the part of the system jf (c l) the operator U_t satisfies U^3 + b U =    *)
(* a U^2 with a integral and b = t, 1 or -1 (ML_DCUBIC); a lies in Ap, b is  *)
(* a unit of Ap; U_t is topologically nilpotent on the corner (MLHK_CORNER_  *)
(* UQ_TOPNILPOTENT); MLHK_H1_SPAN_NILPOTENT_CUBIC gives U_t z = 0.           *)
(* ------------------------------------------------------------------------- *)

let MLHK_SQ_DIVIDES = prove
 (`!t n. t EXP 2 divides n ==> t divides n`,
  REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE);;

let mlhk_uqzero_tm =
  let vs = map mlhk_var
    ["N"; "sp"; "O"; "k"; "pl"; "thetabar"; "p"; "n"; "es"; "ms"; "i0";
     "pik"] in
  let pvs = [`Ap:P ring`; mk_var("hAp",mk_fun_ty mlhk_r_ty `:P`);
             `Fr:W ring`; `jf:P->W`; `c:num->P`] in
  let hy = [el 0 mlhk_fin] @
           map (fun i -> el i mlhk_ant0) [0; 1; 2; 4; 5; 14; 16] @
           map (fun i -> el i mlhk_corner) [4; 5; 6; 7; 8; 9] in
  let extra = mlrk_parse_ctx (vs @ pvs)
   ("DVR Ap /\\ ring_char Ap = 0 /\\ ring_homomorphism (O,Ap) hAp /\\ " ^
    "finite_algebra (O,Ap) hAp /\\ field_of_fractions (Ap,Fr) jf /\\ " ^
    "M0 divides N /\\ newform M0 2 f0 /\\ " ^
    "qcoefficient (&1) f0 1 = Cx(&1) /\\ " ^
    "gamma0_normalized_eigenform M0 2 f0 /\\ " ^
    "ring_monomorphism (subring_generated complex_ring " ^
    "{qcoefficient (&1) f0 l | l | prime l /\\ ~(l divides M0) /\\ " ^
    "~(l IN sp)}," ^
    "Ap) e0 /\\ " ^
    "(!l. prime l /\\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = c l) /\\ " ^
    "prime t /\\ t EXP 2 divides N /\\ ~(t EXP 3 divides N) /\\ " ^
    "~(t = p) /\\ thetabar (INL t) = ring_0 k " ^
    "==> !z. z IN module_span Fr " ^ mlhk_s_h1 "Fr" ^
    " (IMAGE (\\y. RESTRICTION " ^ mlhk_s_gam ^
    " (\\x. jf (hAp (y x)))) " ^ mlhk_s_cor ^ ") /\\ " ^
    "(!l. prime l /\\ ~(l IN sp) ==> " ^ mlhk_s_tn ^
    " l (ring_module Fr) z = SND " ^ mlhk_s_h1 "Fr" ^ " (jf (c l)) z) " ^
    "==> " ^ mlhk_s_tn ^ " t (ring_module Fr) z = group_id (FST " ^
    mlhk_s_h1 "Fr" ^ ")") in
  let ea,con = dest_imp extra in
  let fv nm = find (fun v -> fst(dest_var v) = nm) (frees extra) in
  list_mk_forall(vs @ pvs @ map fv ["M0"; "f0"; "e0"; "t"],
    mk_imp(list_mk_conj(hy @ conjuncts ea),con));;

let mlhk_lab_uqzero =
  ["finsp"; "n0"; "primes"; "dvro"; "res"; "adic"; "pp"; "pnu"; "split";
   "i0n"; "pikh"; "pikc"; "pikg"; "cpar"; "dvrA"; "chA"; "hA"; "finA";
   "frac"; "m0"; "nf"; "q1"; "eig"; "mono"; "eval"; "pt"; "tsq"; "tcu";
   "tnp"; "tb0"];;

let MLHK_UQ_ZERO_AT_POINT = prove
 (mlhk_uqzero_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(MLHK_LABELS mlhk_lab_uqzero) THEN
  (* The rings. *)
  USE_THEN "frac" (fun th ->
    let cs = CONJUNCTS(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th) in
    LABEL_TAC "fldF" (el 1 cs) THEN LABEL_TAC "monoF" (el 2 cs) THEN
    LABEL_TAC "homF" (el 3 cs)) THEN
  MLRK_USE ["monoF"; "chA"] (fun ths -> LABEL_TAC "chF"
    (TRANS (SYM(MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE (el 0 ths)))
           (el 1 ths))) THEN
  MLRK_USE ["mono"; "monoF"] (fun ths -> LABEL_TAC "monoe"
    (MATCH_MP RING_MONOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  MLRK_USE ["hA"; "homF"] (fun ths -> LABEL_TAC "homjh"
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  USE_THEN "dvrA" (fun th ->
    let pid = CONJUNCT1(GEN_REWRITE_RULE I [DVR] th) in
    LABEL_TAC "pidA" pid THEN
    LABEL_TAC "idA" (MATCH_MP PID_IMP_INTEGRAL_DOMAIN pid)) THEN
  USE_THEN "dvro" (fun th ->
    let th' = GEN_REWRITE_RULE I [DVR] th in
    LABEL_TAC "pidO" (CONJUNCT1 th') THEN
    LABEL_TAC "locO" (CONJUNCT1(CONJUNCT2 th')) THEN
    LABEL_TAC "noeO" (MATCH_MP PID_IMP_NOETHERIAN_RING (CONJUNCT1 th')))
  THEN
  USE_THEN "res" (fun th ->
    LABEL_TAC "maxO" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th) THEN
    LABEL_TAC "fldk" (MATCH_MP RESIDUE_MAP_FIELD th)) THEN
  SUBGOAL_THEN `ring_of_num (O:R ring) p IN ring_kernel (O,(k:K ring)) pl`
  (LABEL_TAC "pinO") THENL
   [USE_THEN "res" (fun th -> REWRITE_TAC
     [CONJUNCT2(GEN_REWRITE_RULE I [residue_map] th)]) THEN
    USE_THEN "pnu" (fun th ->
      REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM; th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(pl:R->K) (ring_of_num O p) = ring_0 k`
  (LABEL_TAC "plp") THENL
   [USE_THEN "pinO" MP_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "pp" (LABEL_TAC "pnz" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "pt" (LABEL_TAC "tnz" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "tsq" (LABEL_TAC "tdiv" o MATCH_MP MLHK_SQ_DIVIDES) THEN
  (* hAp is injective; Ap has a free basis over O. *)
  SUBGOAL_THEN
   `!x. x IN ring_carrier (O:R ring) /\ (hAp:R->P) x = ring_0 Ap
        ==> x = ring_0 O`
  (LABEL_TAC "injA") THENL
   [X_GEN_TAC `x:R` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`O:R ring`; `Ap:P ring`; `ring_kernel (O:R ring,(k:K ring)) pl`;
      `p:num`; `hAp:R->P`; `x:R`] DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE) THEN
    MLRK_USE ["dvro"; "maxO"; "pinO"; "pnz"; "hA"; "chA"]
     (fun ths -> REWRITE_TAC ths) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLRK_USE ["pidO"; "idA"; "finA"; "injA"] (fun ths ->
    MP_TAC(MATCH_MP MLDP_FINITE_ALGEBRA_FREE_BASIS (end_itlist CONJ ths)))
  THEN
  DISCH_THEN(X_CHOOSE_THEN `nb:num` (X_CHOOSE_THEN `wb:num->P`
   (LABEL_TAC "fb" o CONJUNCT1))) THEN
  (* The cubic relation on the part of the system. *)
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   [`N:num`; `sp:num->bool`; `Fr:W ring`;
    `\l:num. (jf:P->W) ((c:num->P) l)`; `M0:num`; `f0:complex->complex`;
    `(jf:P->W) o (e0:complex->P)`; `t:num`] ML_DCUBIC)) THEN
  ANTS_TAC THENL
   [MLRK_USE
     ["n0"; "finsp"; "primes"; "fldF"; "chF"; "m0"; "nf"; "q1"; "eig";
      "monoe"; "pt"; "tsq"; "tcu"]
     (fun ths -> REWRITE_TAC ths) THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    AP_TERM_TAC THEN USE_THEN "eval" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:W` (X_CHOOSE_THEN `b1:W`
   (CONJUNCTS_THEN2 (LABEL_TAC "a1in") (CONJUNCTS_THEN2 (LABEL_TAC "a1int")
     (CONJUNCTS_THEN2 (LABEL_TAC "cases") (LABEL_TAC "cub")))))) THEN
  (* a1 is the image of an element of Ap, b1 of a unit of Ap. *)
  MLRK_USE ["pidA"; "frac"; "a1int"] (fun ths ->
    MP_TAC(MATCH_MP MLHK_INTEGRAL_IN_IMAGE (end_itlist CONJ ths))) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:P` (CONJUNCTS_THEN2 (LABEL_TAC "a1eq")
   (LABEL_TAC "a0in"))) THEN
  SUBGOAL_THEN `?b0:P. ring_unit Ap b0 /\ (b1:W) = (jf:P->W) b0`
  (X_CHOOSE_THEN `b0:P` (CONJUNCTS_THEN2 (LABEL_TAC "b0un")
    (LABEL_TAC "b1eq"))) THENL
   [SUBGOAL_THEN
     `b1 = ring_of_num (Fr:W ring) t \/
      b1 = ring_neg Fr (ring_1 Fr) \/ b1 = ring_1 Fr`
    MP_TAC THENL
     [USE_THEN "cases" MP_TAC THEN SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `ring_of_num (Ap:P ring) t` THEN
      USE_THEN "homF" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
      USE_THEN "hA" (fun th -> REWRITE_TAC
       [GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `O:R ring` THEN
      USE_THEN "hA" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(ISPECL
       [`O:R ring`; `k:K ring`; `pl:R->K`; `p:num`; `t:num`]
       RESIDUE_MAP_RING_OF_NUM_UNIT) THEN
      MLRK_USE ["res"; "fldk"; "plp"; "pp"] (fun ths -> REWRITE_TAC ths) THEN
      MLRK_USE ["pp"; "pt"; "tnp"] (fun ths -> REWRITE_TAC
       [MATCH_MP DIVIDES_PRIME_PRIME (CONJ (el 0 ths) (el 1 ths));
        GSYM(el 2 ths)]) THEN
      USE_THEN "tnp" (fun th -> MESON_TAC[th]);
      EXISTS_TAC `ring_neg (Ap:P ring) (ring_1 Ap)` THEN
      SIMP_TAC[RING_UNIT_NEG; RING_UNIT_1] THEN
      USE_THEN "homF" (fun th -> REWRITE_TAC
       [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG th)
                 (ISPEC `Ap:P ring` RING_1);
        MATCH_MP RING_HOMOMORPHISM_1 th]);
      EXISTS_TAC `ring_1 (Ap:P ring)` THEN REWRITE_TAC[RING_UNIT_1] THEN
      USE_THEN "homF" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th])];
    ALL_TAC] THEN
  (* The corner: a submodule of H^1, stable under U_t, on which U_t is       *)
  (* topologically nilpotent; H^1 is finitely generated.                     *)
  MLRK_USE ["n0"; "split"; "i0n"] (fun ths -> LABEL_TAC "csub"
   (MATCH_MP MLHK_CORNER_SUBMODULE (end_itlist CONJ ths))) THEN
  MLRK_USE
   ["n0"; "dvro"; "res"; "adic"; "split"; "i0n"; "pikh"; "pikc"; "pikg";
    "pt"; "tdiv"; "tb0"]
   (fun ths ->
     let th = MATCH_MP MLHK_CORNER_UQ_TOPNILPOTENT (end_itlist CONJ ths) in
     LABEL_TAC "stab" (CONJUNCT1 th) THEN LABEL_TAC "nil" (CONJUNCT2 th))
  THEN
  MLRK_USE ["n0"; "dvro"; "res"; "adic"] (fun ths -> LABEL_TAC "fgH"
   (CONJUNCT1(MATCH_MP MLT1_H1_BASIS (end_itlist CONJ ths)))) THEN
  USE_THEN "tnz" (fun th ->
    let hsub = ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF in
    LABEL_TAC "uoh" (MATCH_MP (ISPEC `O:R ring` MLLIFT_HECKE_T_HOMOMORPHISM)
                      (CONJ th hsub)) THEN
    LABEL_TAC "ufh" (MATCH_MP (ISPEC `Fr:W ring` MLLIFT_HECKE_T_HOMOMORPHISM)
                      (CONJ th hsub))) THEN
  (* U_t over Fr covers U_t over O on the casts. *)
  MLRK_CTX_TAC
   ["!y. y IN IMAGE (es i0) (group_carrier (FST (cohcarrier_h1 N \
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) ==> \
     cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) t \
     (ring_module Fr) (RESTRICTION (cohcarrier_gamma_h N \
     (group_carrier(unit_group(integer_mod_ring N)))) (\\x. jf (hAp (y x)))) \
     = RESTRICTION (cohcarrier_gamma_h N \
     (group_carrier(unit_group(integer_mod_ring N)))) (\\x. jf (hAp \
     (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) t \
     (ring_module O) y x)))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "comp")) THENL
   [X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `Fr:W ring`; `N:num`;
      `group_carrier(unit_group(integer_mod_ring N))`; `t:num`;
      `ring_module (O:R ring)`; `ring_module (Fr:W ring)`;
      `\v:R. (jf:P->W) ((hAp:R->P) v)`; `y:int^2^2->R`]
     MLLIFT_COEFF_MAP_HECKE_T) THEN
    REWRITE_TAC[cohcarrier_coeff_map; o_DEF; MODULE_RING_MODULE;
                RING_MODULE_FST_SND; CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "tnz" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "homjh" (MP_TAC o
        MATCH_MP GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP) THEN
      REWRITE_TAC[o_DEF];
      USE_THEN "csub" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1 o
        GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MLRK_X_GEN_TAC "z" THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zin") (LABEL_TAC "zeig")) THEN
  (* z is parabolic, so the cubic relation holds at z. *)
  MLRK_USE ["homjh"; "cpar"; "zin"] (fun ths ->
    MLRK_CTX_TAC ["O"; "Fr"; "jf o hAp"; "z"] (fun tms ->
      LABEL_TAC "zpar" (MATCH_MP
       (REWRITE_RULE[o_THM; CARRIER_SUBGROUP_OF] (ISPECL
         [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
          el 0 tms; el 1 tms; el 2 tms; lhand(concl(el 1 ths)); el 3 tms]
         MLHK_SPAN_PARABOLIC))
       (end_itlist CONJ ths)))) THEN
  MLRK_USE ["cub"; "zpar"; "zeig"; "a1eq"; "b1eq"] (fun ths ->
    LABEL_TAC "rel" (SUBS [el 3 ths; el 4 ths]
      (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))))) THEN
  MLRK_USE
   ["locO"; "noeO"; "maxO"; "hA"; "fb"; "frac"; "fgH"; "csub"; "uoh";
    "stab"; "nil"; "ufh"; "comp"; "a0in"; "b0un"; "zin"; "rel"]
   (fun ths ->
     ACCEPT_TAC(MATCH_MP MLHK_H1_SPAN_NILPOTENT_CUBIC
      (end_itlist CONJ
        (ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF ::
         ths)))));;

(* ------------------------------------------------------------------------- *)
(* (T3): at a point (Ap, hAp, chp) of the local algebra with a field of      *)
(* fractions (Fr, jf), on the classes over Fr of the system of the point in  *)
(* the span of the casts of the corner: U_t = 0 at t^2 | N (MLHK_UQ_ZERO_AT_ *)
(* POINT with (L1)); U_t U_t = 1 at a prime t that divides N exactly once    *)
(* ((L3) gives t | M0 for the newform of the point; MLHK_UQ_SIGN_AT_POINT).  *)
(* ------------------------------------------------------------------------- *)

let ML_T1_CORNER_UQ_AT_POINT = prove
 (mlhk_t3_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_level @ mlhk_lab_corner @
    mlhk_lab_point @ ["frac"])) THEN
  (* The newform of the point. *)
  MLRK_USE
   ["n0"; "primes"; "dvro"; "ch0"; "res"; "adic"; "theta"; "tbk"; "tht";
    "pl0"; "l0sp"; "l0c"; "l0ne"; "ial"]
   (fun ths -> LABEL_TAC "homPJ"
     (el 6 (CONJUNCTS(MATCH_MP ML_T1_RING (end_itlist CONJ ths))))) THEN
  MLRK_USE ["homPJ"; "chp"] (fun ths -> LABEL_TAC "homc"
   (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  USE_THEN "dvrA" (fun th -> LABEL_TAC "idA"
   (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
     (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)))) THEN
  USE_THEN "frac" (fun th ->
    let cs = CONJUNCTS(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th) in
    LABEL_TAC "homF" (el 3 cs)) THEN
  MLRK_USE ["hA"; "homF"] (fun ths -> LABEL_TAC "homjh"
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  MLRK_USE ["n0"; "primes"; "idA"; "chA"; "homc"] (fun ths ->
    MP_TAC(REWRITE_RULE[o_THM]
     (MATCH_MP MLPT_POINT_NEWFORM (end_itlist CONJ ths)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (MLRK_X_CHOOSE_THEN "e0"
     (MLHK_LABELS ["m0"; "nf"; "q1"; "eig"; "mono"; "eval"])))) THEN
  CONJ_TAC THENL
   [(* t^2 divides N *)
    X_GEN_TAC `t:num` THEN MLRK_X_GEN_TAC "zc" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MLHK_LABELS ["pt"; "tsq"; "zin"; "zeig"]) THEN
    MLRK_USE ["lv1"; "pt"; "tsq"] (fun ths ->
      let cs = CONJUNCTS(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))) in
      LABEL_TAC "tcu" (el 0 cs) THEN LABEL_TAC "tnp" (el 1 cs) THEN
      LABEL_TAC "tb0" (el 2 cs)) THEN
    MLRK_USE (mlhk_lab_uqzero @ ["zin"; "zeig"]) (fun ths ->
      let hs,zs = chop_list 30 ths in
      ACCEPT_TAC(MATCH_MP
       (MATCH_MP MLHK_UQ_ZERO_AT_POINT (end_itlist CONJ hs))
       (end_itlist CONJ zs)));
    ALL_TAC] THEN
  (* t divides N exactly once *)
  X_GEN_TAC `t:num` THEN MLRK_X_GEN_TAC "zc" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MLHK_LABELS ["pt"; "tdiv"; "tnsq"; "zin"; "zeig"]) THEN
  MLRK_USE
   (["lv3"; "pt"; "tdiv"; "tnsq"] @ mlhk_lab_point @
    ["m0"; "nf"; "q1"; "eig"; "mono"; "eval"])
   (fun ths -> LABEL_TAC "tm0"
     (CONJUNCT1(MATCH_MP (hd ths) (end_itlist CONJ (tl ths))))) THEN
  MLRK_USE
   ["n0"; "finsp"; "primes"; "frac"; "chA"; "m0"; "nf"; "q1"; "eig"; "mono";
    "eval"; "pt"; "tm0"; "tnsq"]
   (fun ths -> MP_TAC(MATCH_MP MLHK_UQ_SIGN_AT_POINT
     (end_itlist CONJ ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "u" (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "uin" (el 0 cs) THEN LABEL_TAC "usq" (el 1 cs) THEN
    LABEL_TAC "usc" (last cs))) THEN
  MLRK_USE ["homjh"; "cpar"; "zin"] (fun ths ->
    MLRK_CTX_TAC ["O"; "Fr"; "jf o hAp"; "zc"] (fun tms ->
      LABEL_TAC "zpar" (MATCH_MP
       (REWRITE_RULE[o_THM; CARRIER_SUBGROUP_OF] (ISPECL
         [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
          el 0 tms; el 1 tms; el 2 tms; lhand(concl(el 1 ths)); el 3 tms]
         MLHK_SPAN_PARABOLIC))
       (end_itlist CONJ ths)))) THEN
  MLRK_USE ["pt"; "zpar"; "zeig"; "usc"; "uin"; "usq"; "homF"] (fun ths ->
    let tnz = MATCH_MP PRIME_IMP_NZ (el 0 ths)
    and hsub = ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF
    and zh1 = MATCH_MP MLT1_PARABOLIC_IN_H1 (el 1 ths)
    and eg = MATCH_MP (el 3 ths) (CONJ (el 1 ths) (el 2 ths))
    and uin = el 4 ths and homF = el 6 ths in
    let j1 = MATCH_MP RING_HOMOMORPHISM_1 homF in
    let jfv = rator(lhand(concl j1)) in
    let win = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ homF uin) in
    let wsq = TRANS
      (SYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL homF) (CONJ uin uin)))
      (TRANS (AP_TERM jfv (el 5 ths)) j1) in
    ACCEPT_TAC(MATCH_MP MLHK_EIGEN_SQUARE
     (end_itlist CONJ [tnz; hsub; zh1; win; wsq; eg]))));;

(* ------------------------------------------------------------------------- *)
(* In the residue field of a ring in which an odd prime is not a unit,       *)
(* 1 <> -1.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MLHK_RESIDUE_ONE_NE_NEG_ONE = prove
 (`!(O:R ring) (k:K ring) pl p.
        residue_map (O,k) pl /\ prime p /\ ~(p = 2) /\
        ~ring_unit O (ring_of_num O p)
        ==> ~(ring_1 k = ring_neg k (ring_1 k))`,
  REPEAT GEN_TAC THEN INTRO_TAC "res pp p2 pnu" THEN
  DISCH_THEN(LABEL_TAC "one") THEN
  USE_THEN "res" (fun th ->
    let th' = GEN_REWRITE_RULE I [residue_map] th in
    LABEL_TAC "fldk" (MATCH_MP RESIDUE_MAP_FIELD th) THEN
    LABEL_TAC "hompl"
     (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (CONJUNCT1 th')) THEN
    LABEL_TAC "ker" (CONJUNCT2 th')) THEN
  SUBGOAL_THEN `(pl:R->K) (ring_of_num O p) = ring_0 k`
  (LABEL_TAC "plp") THENL
   [USE_THEN "ker" (MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num (O:R ring) p`) THEN
    USE_THEN "pnu" (fun th ->
      REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM; th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `p:num`; `2`]
    RESIDUE_MAP_RING_OF_NUM_UNIT) THEN
  MLRK_USE ["res"; "fldk"; "plp"; "pp"] (fun ths -> REWRITE_TAC ths) THEN
  MLRK_USE ["pp"; "p2"] (fun ths -> REWRITE_TAC
   [MATCH_MP DIVIDES_PRIME_PRIME (CONJ (el 0 ths) PRIME_2); el 1 ths]) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`;
                 `ring_of_num (O:R ring) 2`] RESIDUE_MAP_UNIT) THEN
  USE_THEN "res" (fun th -> REWRITE_TAC[th; RING_OF_NUM]) THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "hompl" (fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; ring_of_num] THEN
  SIMP_TAC[RING_ADD_LZERO; RING_1] THEN
  USE_THEN "one" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SIMP_TAC[RING_ADD_RNEG; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* U_t over the ring of a point. Under the hypotheses of a corner            *)
(* realization with the three hypotheses on the level, at a point (Ap, hAp,  *)
(* chp) of the local algebra, a class zc in the Ap-span of the casts of the  *)
(* corner with the system of the point has U_t zc = 0 at t^2 | N, and        *)
(* U_t zc = u zc at a prime t that divides N exactly once, with u = 1 if     *)
(* thetabar (INL t) = 1 and u = -1 if thetabar (INL t) = -1. (The class is   *)
(* cast into a field of fractions of Ap, where (T3) and MLHK_UQ_SIGN_AT_     *)
(* POINT with (L3) apply, and the result descends.)                          *)
(* ------------------------------------------------------------------------- *)

(* A class in a span is a class, and 0 times it is the class 0. *)

let MLHK_SPAN_ZERO_SMUL = prove
 (`!M (H:int->bool) (r:B ring) s z.
        H subgroup_of unit_group(integer_mod_ring M) /\
        z IN module_span r (cohcarrier_h1 M H (ring_module r)) s
        ==> z IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
            SND(cohcarrier_h1 M H (ring_module r)) (ring_0 r) z =
            group_id(FST(cohcarrier_h1 M H (ring_module r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (cohcarrier_h1 M H (ring_module (r:B ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `s:(int^2^2->B)->bool` o
      MATCH_MP SUBMODULE_MODULE_SPAN) THEN
    REWRITE_TAC[SUBMODULE_GEN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:B ring`; `FST(cohcarrier_h1 M H (ring_module (r:B ring)))`;
      `SND(cohcarrier_h1 M H (ring_module (r:B ring)))`] MODULE_0_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* (U): by (T2) at tq = 0 where q^2 | N, and at tq = 1 or tq = -1 where q    *)
(* divides N exactly once (the sign is the same at all points: it is read    *)
(* off thetabar (INL q), and 1 <> -1 in the residue field).                  *)
(* ------------------------------------------------------------------------- *)

let mlhk_th_tm = mlrk_parse_ctx mlhk_v17 mlhk_s_th;;

(* ========================================================================= *)
(* Section 7. (P): at a level prime to p a unit of the local algebra acts as *)
(* T_p.                                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A good prime q of sp at a character x0 of the Hecke algebra away from sp  *)
(* into a principal ideal domain Ap of characteristic 0. There is a newform  *)
(* (M1, f1) with an embedding iota of the ring of its coefficients a_l, l    *)
(* outside sp or l = q, into Ap: iota (a_l) = x0 (T_l) outside sp, and T_q   *)
(* acts as iota (a_q) on every parabolic class over Ap with the system of    *)
(* x0. (Over a field of fractions Fr of Ap the operator T_q is a scalar on   *)
(* the part of x0 (ML_DGOOD), so an eigenclass there gives a character of    *)
(* the algebra away from sp DIFF {q}; it has its values in Ap, and its       *)
(* newform is (M1, f1).)                                                     *)
(* ------------------------------------------------------------------------- *)

let MLHK_GOOD_PRIME_AT_POINT = prove
 (`!N (sp:num->bool) q (Ap:P ring)
     (x0:((complex->complex)->complex->complex)->P).
        FINITE sp /\ ~(N = 0) /\
        (!r. prime r /\ r divides N ==> r IN sp) /\
        prime q /\ ~(q divides N) /\ q IN sp /\
        PID Ap /\ ring_char Ap = 0 /\
        ring_homomorphism (gamma0_hecke_algebra N sp,Ap) x0
        ==> ?M1 f1 iota.
              M1 divides N /\ newform M1 2 f1 /\
              qcoefficient (&1) f1 1 = Cx(&1) /\
              gamma0_normalized_eigenform M1 2 f1 /\
              ring_monomorphism
               (subring_generated complex_ring
                 {qcoefficient (&1) f1 l | l |
                  prime l /\ ~(l divides M1) /\ ~(l IN sp DIFF {q})},Ap)
               iota /\
              (!l. prime l /\ ~(l IN sp)
                   ==> iota (qcoefficient (&1) f1 l) =
                       x0 (heckerest N (hecke l 2))) /\
              (!zc. zc IN period_parabolic_homs
                      (cohcarrier_gamma_h N
                        (group_carrier(unit_group(integer_mod_ring N))))
                      (ring_module Ap) /\
                    (!l. prime l /\ ~(l IN sp)
                         ==> cohcarrier_hecke_t N
                              (group_carrier(unit_group(integer_mod_ring N)))
                              l (ring_module Ap) zc =
                             SND (cohcarrier_h1 N
                              (group_carrier(unit_group(integer_mod_ring N)))
                              (ring_module Ap))
                              (x0 (heckerest N (hecke l 2))) zc)
                    ==> cohcarrier_hecke_t N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         q (ring_module Ap) zc =
                        SND (cohcarrier_h1 N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         (ring_module Ap))
                         (iota (qcoefficient (&1) f1 q)) zc)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   ["finsp"; "n0"; "primes"; "pq"; "qnd"; "qsp"; "pidA"; "chA"; "homx0"])
  THEN
  (* A field of fractions Fr of Ap; the character jf o x0 into Fr. *)
  USE_THEN "pidA" (LABEL_TAC "idA" o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  USE_THEN "idA" (MP_TAC o MATCH_MP MLRK_FRACTION_FIELD) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "Fr" (MLRK_X_CHOOSE_THEN "jf"
   (LABEL_TAC "frac"))) THEN
  USE_THEN "frac" (fun th ->
    let cs = CONJUNCTS(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th) in
    LABEL_TAC "fldF" (el 1 cs) THEN LABEL_TAC "monoF" (el 2 cs) THEN
    LABEL_TAC "homF" (el 3 cs)) THEN
  MLRK_USE ["monoF"; "chA"] (fun ths -> LABEL_TAC "chF"
    (TRANS (SYM(MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE (el 0 ths)))
           (el 1 ths))) THEN
  USE_THEN "monoF" (LABEL_TAC "injF" o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MLRK_USE ["homx0"; "homF"] (fun ths -> LABEL_TAC "homx"
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp)
        ==> heckerest N (hecke l 2) IN
            ring_carrier (gamma0_hecke_algebra N sp)`
  (LABEL_TAC "tlin") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `sp:num->bool`; `l:num`] MLT1_TTL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MLT1_TTL_CARRIER THEN
    USE_THEN "primes" ACCEPT_TAC;
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> x0 (heckerest N (hecke l 2)) IN \
     ring_carrier Ap"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "cin")) THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MLRK_USE ["homx0"; "tlin"] (fun ths -> FIRST_ASSUM(fun a ->
      ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
        (CONJ (el 0 ths) (MATCH_MP (el 1 ths) a)))));
    ALL_TAC] THEN
  (* The newform of jf o x0 over Fr; T_q is a scalar aq on its whole part    *)
  (* (ML_DGOOD).                                                             *)
  MLRK_USE ["n0"; "primes"; "fldF"; "chF"; "homx"] (fun ths ->
    MP_TAC(MATCH_MP MLPT_POINT_NEWFORM (end_itlist CONJ
     [el 0 ths; el 1 ths; MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN (el 2 ths);
      el 3 ths; el 4 ths]))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `g0:complex->complex`
   (MLRK_X_CHOOSE_THEN "e0" (LABEL_TAC "nf")))) THEN
  MLRK_CTX_TAC
   ["Fr"; "\\l:num. (jf o x0) (heckerest N (hecke l 2))"; "e0"]
   (fun tms -> MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
     [`N:num`; `sp:num->bool`; el 0 tms; el 1 tms; `M0:num`;
      `g0:complex->complex`; el 2 tms; `q:num`] ML_DGOOD))) THEN
  ANTS_TAC THENL
   [MLRK_USE ["n0"; "finsp"; "primes"; "fldF"; "chF"; "nf"; "pq"; "qnd"]
     (fun ths -> REWRITE_TAC ths);
    ALL_TAC] THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "aq" (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "aqin" (el 0 cs) THEN LABEL_TAC "dgood" (el 2 cs)) o
    CONJUNCT2) THEN
  (* A nonzero eigenclass yc of jf o x0 over Fr: an eigenclass of T_q too,   *)
  (* so a character x1 of the Hecke algebra away from sp DIFF {q}.           *)
  MLRK_USE ["n0"; "primes"; "fldF"; "chF"; "homx"] (fun ths ->
    MP_TAC(MATCH_MP MLPT_EIGENCLASS_OF_POINT (end_itlist CONJ ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "yc" (CONJUNCTS_THEN2 (LABEL_TAC "ypar")
   (CONJUNCTS_THEN2 (LABEL_TAC "yne") (LABEL_TAC "yeig")))) THEN
  MLRK_USE ["dgood"; "ypar"; "yeig"] (fun ths -> LABEL_TAC "yq"
    (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  SUBGOAL_THEN
   `(!r1. prime r1 /\ r1 divides N ==> r1 IN sp DIFF {q}) /\
    ~(q IN sp DIFF {q})`
  (CONJUNCTS_THEN2 (LABEL_TAC "primes1") (LABEL_TAC "qout")) THENL
   [REWRITE_TAC[IN_DIFF; IN_SING] THEN X_GEN_TAC `r1:num` THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "primes" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      REMOVE_THEN "qnd" MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp DIFF {q})
        ==> heckerest N (hecke l 2) IN
            ring_carrier (gamma0_hecke_algebra N (sp DIFF {q}))`
  (LABEL_TAC "tlin1") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `(sp:num->bool) DIFF {q}`; `l:num`]
      MLT1_TTL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MLT1_TTL_CARRIER THEN
    USE_THEN "primes1" ACCEPT_TAC;
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["Fr"; "yc";
    "\\l:num. if l = q then aq else (jf o x0) (heckerest N (hecke l 2))"]
   (fun tms -> MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
     [`N:num`; `(sp:num->bool) DIFF {q}`; el 0 tms; el 1 tms; el 2 tms]
     MLPT_POINT_OF_EIGENCLASS))) THEN
  ANTS_TAC THENL
   [MLRK_USE ["n0"; "primes1"; "chF"; "ypar"; "yne"]
     (fun ths -> REWRITE_TAC ths) THEN
    USE_THEN "fldF" (fun th ->
      REWRITE_TAC[MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN th]) THEN
    X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_DIFF; IN_SING] THEN
    ASM_CASES_TAC `l:num = q` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MLRK_USE ["aqin"; "yq"] (fun ths -> REWRITE_TAC ths);
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MLRK_USE ["homx"; "tlin"] (fun ths ->
          MATCH_MP_TAC(MATCH_MP
           (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
           (el 0 ths)) THEN
          MATCH_MP_TAC(el 1 ths)) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "yeig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "x1" (CONJUNCTS_THEN2 (LABEL_TAC "homx1")
   (LABEL_TAC "x1val"))) THEN
  (* x1 comes from a character xp into Ap; xp agrees with x0 at the T_l, l   *)
  (* outside sp, and jf (xp T_q) = aq.                                       *)
  MLRK_USE ["n0"; "pidA"; "frac"; "homx1"] (fun ths ->
    MP_TAC(MATCH_MP MLRK_HECKE_POINT_FACTOR (end_itlist CONJ ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "xp" (CONJUNCTS_THEN2 (LABEL_TAC "homxp")
   (LABEL_TAC "xpval"))) THEN
  MLRK_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> xp (heckerest N (hecke l 2)) = \
     x0 (heckerest N (hecke l 2))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "xpl")) THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l:num = q)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((l:num) IN sp)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `prime l /\ ~(l IN sp DIFF {q})` (LABEL_TAC "lout") THENL
     [ASM_REWRITE_TAC[IN_DIFF; IN_SING]; ALL_TAC] THEN
    USE_THEN "injF" MATCH_MP_TAC THEN
    USE_THEN "lout" (fun lo ->
      MLRK_USE ["tlin1"; "homxp"; "xpval"; "x1val"] (fun ths ->
        let tin = MATCH_MP (el 0 ths) lo in
        let xin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                   (CONJ (el 1 ths) tin) in
        REWRITE_TAC[xin; MATCH_MP (el 2 ths) tin; MATCH_MP (el 3 ths) lo]))
    THEN
    ASM_REWRITE_TAC[o_THM] THEN
    USE_THEN "cin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLRK_USE ["pq"; "qout"; "tlin1"; "xpval"; "x1val"] (fun ths ->
    let lo = CONJ (el 0 ths) (el 1 ths) in
    let tin = MATCH_MP (el 2 ths) lo in
    LABEL_TAC "tqin" tin THEN
    LABEL_TAC "xpq" (REWRITE_RULE[]
     (TRANS (MATCH_MP (el 3 ths) tin) (MATCH_MP (el 4 ths) lo)))) THEN
  (* The newform of xp over Ap: its ring of coefficients contains a_q.       *)
  MLRK_USE ["n0"; "primes1"; "idA"; "chA"; "homxp"] (fun ths ->
    MP_TAC(MATCH_MP MLPT_POINT_NEWFORM (end_itlist CONJ ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:num` (X_CHOOSE_THEN `f1:complex->complex`
   (MLRK_X_CHOOSE_THEN "iota" (MLHK_LABELS
     ["m1div"; "nf1"; "q11"; "eig1"; "mono1"; "eval1"])))) THEN
  MAP_EVERY EXISTS_TAC [`M1:num`; `f1:complex->complex`] THEN
  MLRK_CTX_TAC ["iota"] (fun tms -> EXISTS_TAC (hd tms)) THEN
  MLRK_USE ["m1div"; "nf1"; "q11"; "eig1"; "mono1"] (fun ths ->
    MAP_EVERY (fun th -> CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) ths) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_THEN(LABEL_TAC "lo") THEN
    SUBGOAL_THEN `prime l /\ ~(l IN sp DIFF {q})` (LABEL_TAC "lout") THENL
     [USE_THEN "lo" (fun th -> REWRITE_TAC[IN_DIFF; th]); ALL_TAC] THEN
    MLRK_USE ["eval1"; "lout"; "xpl"; "lo"] (fun ths ->
      ACCEPT_TAC(TRANS (MATCH_MP (el 0 ths) (el 1 ths))
                       (MATCH_MP (el 2 ths) (el 3 ths))));
    ALL_TAC] THEN
  MLRK_X_GEN_TAC "zc" THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zpar") (LABEL_TAC "zeig")) THEN
  (* iota (a_q) = xp T_q; descent from Fr, where T_q is the scalar aq =     *)
  (* jf (xp T_q) on the part of jf o x0.                                     *)
  MLRK_USE ["eval1"; "pq"; "qout"] (fun ths ->
    SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLRK_CTX_TAC
   ["Ap"; "Fr"; "jf"; "zc"; "xp (heckerest N (hecke q 2))"]
   (fun tms -> MATCH_MP_TAC(ISPECL
     ([`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `q:num`] @
      tms) MLRK_COEFF_EIGEN_DESCENT)) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  MLRK_USE ["monoF"; "xpq"] (fun ths -> REWRITE_TAC ths) THEN
  USE_THEN "zpar" (fun th ->
    REWRITE_TAC[MATCH_MP MLT1_PARABOLIC_IN_H1 th]) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pq" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    MLRK_USE ["homxp"; "tqin"] (fun ths -> ACCEPT_TAC
     (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (el 0 ths) (el 1 ths))));
    ALL_TAC] THEN
  USE_THEN "dgood" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MLRK_USE ["homF"; "zpar"] (fun ths -> ACCEPT_TAC
     (MATCH_MP MLRK_COEFF_MAP_PARABOLIC (end_itlist CONJ
       [ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF;
        el 0 ths; el 1 ths])));
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  MLRK_USE ["homF"; "zpar"; "cin"; "zeig"] (fun ths -> FIRST_ASSUM(fun lo ->
    ACCEPT_TAC(MATCH_MP MLRK_COEFF_EIGEN_ASCENT (end_itlist CONJ
     [MATCH_MP PRIME_IMP_NZ (CONJUNCT1 lo);
      ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF;
      el 0 ths; MATCH_MP MLT1_PARABOLIC_IN_H1 (el 1 ths);
      MATCH_MP (el 2 ths) lo; MATCH_MP (el 3 ths) lo])))));;

(* ------------------------------------------------------------------------- *)
(* The data of a point for ML_ATP_UNIT_TP_POINTWISE (FLT/ml_p_points.        *)
(* ml). The hypotheses of that theorem at a point are taken from it by code, *)
(* at the local algebra with the kernel of its residue map, for one point    *)
(* (Ap, hAp, chp) with a maximal ideal mp of Ap, a level M1, a newform f1    *)
(* and an embedding iota (mlhk_ptcl); mlhk_tpcl says that T_p acts as iota   *)
(* (a_p) on the parabolic classes over Ap with the system of the point.      *)
(* MLHK_POINT_DATA: every point of the local algebra at a level prime to p   *)
(* has such data (the residual representation at the point is rbar over the  *)
(* residue field of Ap, absolutely irreducible; the Frobenius traces are     *)
(* those of rT; the newform is that of MLHK_GOOD_PRIME_AT_POINT at p).       *)
(* ------------------------------------------------------------------------- *)

let mlhk_atp_th =
  INST_TYPE [mlhk_q_ty,`:A`; mlhk_x_ty,`:E`; mlhk_px_ty,`:X`]
    ML_ATP_UNIT_TP_POINTWISE;;
let mlhk_atp_vs,mlhk_atp_ant =
  let vs,bod = strip_forall(concl mlhk_atp_th) in
  vs,conjuncts(lhand bod);;
if not(length mlhk_atp_vs = 13 && length mlhk_atp_ant = 14)
then failwith "mlhk: the shape of ML_ATP_UNIT_TP_POINTWISE" else ();;

let mlhk_mT_tm = mlrk_parse_ctx mlhk_v17
 ("ring_kernel (" ^ mlhk_s_th ^ ",k) (hecke_local_residue O " ^
  "(gamma0_hecke_algebra N sp) k pl theta)");;
let mlhk_mp = mk_var("mp",mk_fun_ty mlhk_px_ty bool_ty);;
let mlhk_M1 = `M1:num` and mlhk_f1 = `f1:complex->complex`;;
let mlhk_iota = mk_var("iota",mk_fun_ty `:complex` mlhk_px_ty);;
let mlhk_ptcl =
  let av s = find (fun v -> fst(dest_var v) = s) mlhk_atp_vs in
  let iv,bod = dest_forall(last mlhk_atp_ant) in
  let at s = mk_comb(av s,iv) in
  let b1 = subst [mlhk_Ap,at "R"; mlhk_mp,at "J"; mlhk_chp,at "chi";
                  mlhk_M1,at "M"; mlhk_f1,at "f"; mlhk_iota,at "iota"]
                 (rand bod) in
  if vfree_in iv b1 then failwith "mlhk: the clause of a point" else
  vsubst [mlhk_qb,av "k"; mlhk_th_tm,av "Tr"; mlhk_mT_tm,av "mT";
          mlhk_rT,av "rT"; mlhk_var "p",av "p"; mlhk_var "sp",av "Sp"] b1;;
if not(length(conjuncts mlhk_ptcl) = 15)
then failwith "mlhk: the fifteen clauses of a point" else ();;
let mlhk_tpcl =
  let zpar = mlrk_parse_ctx mlhk_zvars
   ("zc IN period_parabolic_homs " ^ mlhk_s_gam ^ " (ring_module Ap)") in
  let con = mlrk_parse_ctx (mlhk_zvars @ [mlhk_f1; mlhk_iota])
   (mlhk_s_tn ^ " p (ring_module Ap) zc = SND " ^ mlhk_s_h1 "Ap" ^
    " (iota (qcoefficient (&1) f1 p)) zc") in
  mk_forall(mlhk_zc,mk_imp(mk_conj(zpar,mlhk_zeig),con));;

let mlhk_v9 = map mlhk_var
 ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar"; "l0"; "p"];;
let mlhk_ptd_hyps =
  mlhk_ahead @ mlhk_ant0 @ [mlhk_p_ndiv] @
  [el 0 mlhk_rhop; el 1 mlhk_rhop; el 2 mlhk_rhop; el 6 mlhk_rhop] @
  mlhk_point;;
let mlhk_ptd_tm =
  list_mk_forall
   ([mlhk_qb] @ mlhk_v9 @ [mlhk_rT; mlhk_rbar; mlhk_Ap; mlhk_hAp; mlhk_chp],
    mk_imp(list_mk_conj mlhk_ptd_hyps,
      list_mk_exists([mlhk_mp; mlhk_M1; mlhk_f1; mlhk_iota],
        mk_conj(mlhk_ptcl,mlhk_tpcl))));;
let mlhk_lab_ptd =
  mlhk_lab_ahead @ mlhk_lab_ant0 @
  ["pnd"; "rad"; "rtr"; "rres"; "rbirr"] @ mlhk_lab_point;;

let MLHK_POINT_DATA = prove
 (mlhk_ptd_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(MLHK_LABELS mlhk_lab_ptd) THEN
  (* The local algebra: its residue map, the projection of the Hecke         *)
  (* algebra; rT and rbar are homomorphisms into GL_2.                       *)
  MLRK_USE
   ["n0"; "primes"; "dvro"; "ch0"; "res"; "adic"; "theta"; "tbk"; "tht";
    "pl0"; "l0sp"; "l0c"; "l0ne"; "ial"]
   (fun ths ->
     let cs = CONJUNCTS(MATCH_MP ML_T1_RING (end_itlist CONJ ths)) in
     LABEL_TAC "resT" (el 0 cs) THEN LABEL_TAC "homPJ" (el 6 cs)) THEN
  USE_THEN "resT" (fun th ->
    LABEL_TAC "homres" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
      (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th))) THEN
    LABEL_TAC "fldk" (MATCH_MP RESIDUE_MAP_FIELD th)) THEN
  USE_THEN "rad" (LABEL_TAC "homrT" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MLRK_USE ["homres"; "homrT"; "rres"] (fun ths -> LABEL_TAC "homrb"
    (MATCH_MP MLHK_RESIDUAL_HOM (end_itlist CONJ ths))) THEN
  (* The point ring: a principal ideal domain, local, with the maximal ideal *)
  (* mp; its residue field; the embedding em of k into it.                   *)
  USE_THEN "dvrA" (fun th ->
    let th' = GEN_REWRITE_RULE I [DVR] th in
    LABEL_TAC "pidA" (CONJUNCT1 th') THEN
    LABEL_TAC "locA" (CONJUNCT1(CONJUNCT2 th'))) THEN
  USE_THEN "maxA" (MLRK_X_CHOOSE_THEN "mp" (CONJUNCTS_THEN2
   (LABEL_TAC "mpmax") (CONJUNCTS_THEN2 (LABEL_TAC "mpad")
     (LABEL_TAC "mpfin")))) THEN
  USE_THEN "mpmax" (fun th ->
    let idl = MATCH_MP MAXIMAL_IMP_RING_IDEAL th in
    LABEL_TAC "fldq" (EQ_MP (SYM(MATCH_MP FIELD_QUOTIENT_RING idl)) th) THEN
    LABEL_TAC "homco" (MATCH_MP RING_HOMOMORPHISM_RING_COSET idl)) THEN
  MLRK_USE ["resT"; "chp"; "locA"; "mpmax"; "chpunit"] (fun ths ->
    LABEL_TAC "imsub" (CONJUNCT2(MATCH_MP MLRK_RESIDUE_KERNEL_IMAGE
     (end_itlist CONJ ths)))) THEN
  MLRK_USE ["resT"; "locA"; "mpmax"; "chp"; "chpunit"] (fun ths ->
    MP_TAC(MATCH_MP MLPT_RESIDUE_MAP_EMBEDDING (end_itlist CONJ ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "em" (CONJUNCTS_THEN2 (LABEL_TAC "emh")
   (CONJUNCTS_THEN2 (LABEL_TAC "emv") (K ALL_TAC)))) THEN
  (* The residual representation at the point: em o rbar is absolutely       *)
  (* irreducible, and it is the reduction of chp o rT on the Galois group.   *)
  MLRK_USE ["fldk"; "fldq"; "emh"; "homrb"; "rbirr"] (fun ths ->
    LABEL_TAC "irr1" (MATCH_MP GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE
     (end_itlist CONJ
       [MATCH_MP FIELD_NONTRIVIAL (el 0 ths);
        MATCH_MP FIELD_NONTRIVIAL (el 1 ths);
        el 2 ths; el 3 ths; el 4 ths]))) THEN
  MLRK_USE ["homrT"; "chp"; "homco"; "homrb"; "emh"] (fun ths ->
    let h1 = MATCH_MP GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE
              (CONJ (el 0 ths) (el 1 ths)) in
    LABEL_TAC "hom2" (CONV_RULE(DEPTH_CONV BETA_CONV)
     (MATCH_MP GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE (CONJ h1 (el 2 ths))))
    THEN
    LABEL_TAC "hom1" (MATCH_MP GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE
     (CONJ (el 3 ths) (el 4 ths)))) THEN
  MLRK_CTX_TAC
   ["!sg. sg IN group_carrier (galois_group (subfield_generated qb {},qb) \
     I) ==> ring_matrix_map em (rbar sg) = ring_matrix_map (ring_coset Ap \
     mp) (ring_matrix_map chp (rT sg))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "rbeq")) THENL
   [MLRK_X_GEN_TAC "sg" THEN DISCH_THEN(LABEL_TAC "sgin") THEN
    MLRK_USE ["rres"; "sgin"] (fun ths ->
      SUBST1_TAC(SYM(MATCH_MP (el 0 ths) (el 1 ths)))) THEN
    MATCH_MP_TAC MLHK_MATRIX_MAP_FACTOR THEN EXISTS_TAC mlhk_th_tm THEN
    MLRK_USE ["homrT"; "sgin"; "emv"] (fun ths ->
      ACCEPT_TAC(CONJ (MATCH_MP GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX
        (CONJ (el 0 ths) (el 1 ths))) (el 2 ths)));
    ALL_TAC] THEN
  MLRK_USE ["fldq"; "hom1"; "hom2"; "irr1"; "rbeq"] (fun ths ->
    let _,args = strip_comb(concl(el 3 ths)) in
    let k0,l1 = dest_pair(el 0 args) in
    let ith = CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
      [k0; l1; el 1 args; el 2 args; el 3 args; rand(concl(el 2 ths))]
      GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_TRACE) in
    let h5 = last(conjuncts(lhand(concl ith))) in
    let gv,b5 = dest_forall h5 in
    let th5 = GEN gv (DISCH (lhand b5)
      (AP_TERM (rator(lhand(rand b5))) (UNDISCH(SPEC gv (el 4 ths))))) in
    LABEL_TAC "airr" (MP ith (end_itlist CONJ
      [el 0 ths; el 1 ths; el 2 ths; el 3 ths; th5]))) THEN
  (* The newform of the point with a_p in the ring of its embedding. *)
  MLRK_USE ["homPJ"; "chp"] (fun ths -> LABEL_TAC "homc"
   (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  MLRK_USE
   ["finsp"; "n0"; "primes"; "pp"; "pnd"; "psp"; "pidA"; "chA"; "homc"]
   (fun ths -> MP_TAC(REWRITE_RULE[o_THM]
     (MATCH_MP MLHK_GOOD_PRIME_AT_POINT (end_itlist CONJ ths)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:num` (X_CHOOSE_THEN `f1:complex->complex`
   (MLRK_X_CHOOSE_THEN "iota" (MLHK_LABELS
     ["m1div"; "nf1"; "q11"; "eig1"; "mono1"; "eval1"; "tpz"])))) THEN
  MLRK_USE ["m1div"; "n0"; "pnd"] (fun ths ->
    LABEL_TAC "m1nz" (MATCH_MP (MESON[DIVIDES_ZERO]
      `!(m:num) n. m divides n /\ ~(n = 0) ==> ~(m = 0)`)
      (CONJ (el 0 ths) (el 1 ths))) THEN
    LABEL_TAC "pndm" (MATCH_MP (MESON[DIVIDES_TRANS]
      `!(m:num) n d. m divides n /\ ~(d divides n) ==> ~(d divides m)`)
      (CONJ (el 0 ths) (el 2 ths)))) THEN
  MLRK_CTX_TAC ["!r. prime r /\\ r divides M1 ==> r IN sp"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "primesm")) THENL
   [MLRK_USE ["m1div"; "primes"] (fun ths ->
      MESON_TAC(DIVIDES_TRANS :: ths));
    ALL_TAC] THEN
  USE_THEN "mono1" (LABEL_TAC "homio" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  (* The traces and determinants at the Frobenius elements outside sp. *)
  SUBGOAL_THEN (last(conjuncts mlhk_ptcl)) (LABEL_TAC "frobc") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MLRK_USE ["rtr"; "homrT"; "chp"; "eval1"] (fun ths ->
        let tr = MATCH_MP (el 0 ths)
                  (end_itlist CONJ [el 0 cs; el 2 cs; el 3 cs; el 4 cs]) in
        let rm = MATCH_MP GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX
                  (CONJ (el 1 ths)
                    (MATCH_MP MLRF_FROBENIUS_IN_GALOIS_GROUP (el 4 cs))) in
        let lo = CONJ (el 0 cs) (el 2 cs) in
        REWRITE_TAC
         [MATCH_MP RING_MATRIX_TRACE_MAP (CONJ (el 2 ths) rm);
          MATCH_MP RING_MATRIX_DET_MAP (CONJ (el 2 ths) rm); tr;
          MATCH_MP MLT1_TTL lo;
          MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (el 2 ths)] THEN
        ACCEPT_TAC(SYM(MATCH_MP (el 3 ths) lo))));
    ALL_TAC] THEN
  MLRK_CTX_TAC ["mp"; "M1"; "f1"; "iota"]
   (fun tms -> MAP_EVERY EXISTS_TAC tms) THEN
  MLRK_USE
   ["chp"; "imsub"; "dvrA"; "mpmax"; "mpad"; "mpfin"; "chA"; "airr";
    "m1nz"; "nf1"; "q11"; "pndm"; "primesm"; "homio"; "frobc"; "tpz"]
   (fun ths ->
     let cs,tps = chop_list 15 ths in
     ACCEPT_TAC(CONJ (end_itlist CONJ cs) (hd tps))));;

(* ------------------------------------------------------------------------- *)
(* (P) ML_T1_HECKE_AT_P. The points of the local algebra with their data     *)
(* (MLHK_POINT_DATA) satisfy the hypotheses of ML_ATP_UNIT_TP_POINTWISE,     *)
(* which gives a unit tp of the local algebra with chi i tp = iota i (a_p)   *)
(* at every point; T_p acts as iota i (a_p) on the classes of the system of  *)
(* the point i, so (T2) at q = p and tq = tp gives the action on the module. *)
(* ------------------------------------------------------------------------- *)

let ML_T1_HECKE_AT_P = prove
 (mlhk_p_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_ahead @ mlhk_lab_ant0 @ ["pnd"] @ mlhk_lab_corner @
    mlhk_lab_rhop)) THEN
  MLHK_CORNER_SETUP_TAC THEN MLHK_POINTS_TAC THEN
  (* The data at every point, as functions of the point. *)
  MLRK_USE
   (mlhk_lab_ahead @ mlhk_lab_ant0 @
    ["pnd"; "rad"; "rtr"; "rres"; "rbirr"; "pts1"])
   (fun ths ->
     let hs,rest = chop_list 26 ths in
     let i = `i:num` in
     let sp1 = SPEC i (hd rest) in
     let ex = MATCH_MP MLHK_POINT_DATA
               (end_itlist CONJ (hs @ CONJUNCTS(UNDISCH sp1))) in
     MP_TAC(PURE_REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
             (GEN i (DISCH (lhand(concl sp1)) ex)))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "mj" (MLRK_X_CHOOSE_THEN "mlev"
   (MLRK_X_CHOOSE_THEN "fnew" (MLRK_X_CHOOSE_THEN "iot"
     (LABEL_TAC "pd"))))) THEN
  (* The local algebra is local; the residual representation of rT is        *)
  (* ordinary at p.                                                          *)
  USE_THEN "resT" (fun th ->
    LABEL_TAC "locT" (MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th) THEN
    LABEL_TAC "maxT" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th) THEN
    LABEL_TAC "homres" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
      (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th)))) THEN
  USE_THEN "rad" (LABEL_TAC "homrT" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MLRK_USE ["homres"; "homrT"; "rres"] (fun ths -> LABEL_TAC "homrb"
    (MATCH_MP MLHK_RESIDUAL_HOM (end_itlist CONJ ths))) THEN
  MLRK_USE ["resT"; "homrT"; "homrb"; "rres"; "rbord"] (fun ths ->
    LABEL_TAC "ordq" (MATCH_MP GALOIS_REP_RESIDUE_MAP_QUOTIENT_ORDINARY_AT
     (end_itlist CONJ ths))) THEN
  (* The unit of ML_ATP_UNIT_TP_POINTWISE. *)
  (MLRK_USE
    ["qbar"; "pp"; "p2"; "finsp"; "psp"; "locT"; "maxT"; "noeT"; "adicT";
     "rad"; "rdet"; "rflat"; "ordq"; "pd"]
    (fun ths ->
      let hs,pds = chop_list 13 ths in
      let i = `i:num` in
      let sp1 = SPEC i (hd pds) in
      let pd1 = GEN i (DISCH (lhand(concl sp1))
                  (CONJUNCT1(UNDISCH sp1))) in
      MLRK_CTX_TAC ["mj"; "mlev"; "fnew"; "iot"] (fun tms ->
        let ith = ISPECL
          [mlhk_qb; mlhk_th_tm; mlhk_mT_tm; mlhk_pa; el 0 tms; mlhk_chi;
           mlhk_np; mlhk_rT; mlhk_var "p"; mlhk_var "sp"; el 1 tms;
           el 2 tms; el 3 tms] ML_ATP_UNIT_TP_POINTWISE in
        MP_TAC(MP ith (end_itlist CONJ (hs @ [pd1])))))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "tp"
   (MLHK_LABELS ["tpin"; "tpunit"; "tpval"])) THEN
  MLRK_CTX_TAC ["tp"] (fun tms -> EXISTS_TAC (hd tms)) THEN
  MLRK_USE ["tpin"; "tpunit"] (fun ths ->
    MAP_EVERY (fun th -> CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) ths) THEN
  (* T_p at the classes of the system of a point, and (T2). *)
  SUBGOAL_THEN
   (vsubst [mlhk_var "p",mlhk_q; mk_var("tp",mlhk_x_ty),mlhk_tq]
           mlhk_pass_pt)
   (LABEL_TAC "pws") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; mlhk_zc] THEN
    DISCH_THEN(MLHK_LABELS ["iln"; "zin"; "zeig"]) THEN
    MLRK_USE ["pts1"; "iln"; "cpar"; "zin"; "zeig"; "pd"; "tpval"]
     (fun ths ->
       let iln = el 1 ths in
       let hAi = el 3 (CONJUNCTS(MATCH_MP (el 0 ths) iln)) in
       let zpar = MATCH_MP MLHK_SPAN_PARABOLIC (end_itlist CONJ
         [ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF;
          hAi; el 2 ths; el 3 ths]) in
       SUBST1_TAC(MATCH_MP (el 6 ths) iln) THEN
       ACCEPT_TAC(MATCH_MP (CONJUNCT2(MATCH_MP (el 5 ths) iln))
         (CONJ zpar (el 4 ths))));
    ALL_TAC] THEN
  MLRK_USE ["pp"; "tpin"; "pws"] (fun ths ->
    MLHK_PASSAGE_THEN (el 0 ths) (el 1 ths) (el 2 ths) ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as they were before the file.                  *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cornerhecke_saved_interface;;
type_invention_error := ml_aut_cornerhecke_saved_tie;;
